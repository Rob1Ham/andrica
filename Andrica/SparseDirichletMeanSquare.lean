import Andrica.SparseProductSquareRecurrence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Andrica.OptimalSeventeenThirtiethsWeylGateway
import Mathlib.Tactic.FieldSimp

/-!
# Sparse Dirichlet polynomial mean square

The exact-square comparison and a second integer cutoff bound the mean
square of a sparse Dirichlet polynomial times an initial polynomial.
The coefficient bound scales quadratically, with a sharper form when the
cube of the sparse support size is at most the time length.
-/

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

/-- Integer comparison length for the short-polynomial branch of the sparse mean square. -/
noncomputable def twoLengthCutoff (R T : ℝ) : ℕ :=
  ⌈max (T ^ (1 / 3 : ℝ)) ((R * T) ^ (1 / 4 : ℝ))⌉₊

theorem twoLengthCutoff_bounds {R T : ℝ} (hR : 1 ≤ R) (hRT : R ≤ T) :
    let u := twoLengthCutoff R T
    1 ≤ u ∧ T ≤ (u : ℝ)^3 ∧ (u : ℝ)^2 ≤ 4*T ∧
      R^2*T/(u : ℝ) ≤ R^(7/4 : ℝ)*T^(3/4 : ℝ) ∧
      (u : ℝ)*R^(3/2 : ℝ)*T^(1/2 : ℝ) ≤
        2*max (R*T) (R^(7/4 : ℝ)*T^(3/4 : ℝ)) := by
  let A := T ^ (1 / 3 : ℝ)
  let B := (R * T) ^ (1 / 4 : ℝ)
  let X := max A B
  let u := twoLengthCutoff R T
  change 1 ≤ u ∧ _
  have hT : 1 ≤ T := hR.trans hRT
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hX : 1 ≤ X := (Real.one_le_rpow hT (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans
    (le_max_left A B)
  have hlo : X ≤ (u : ℝ) := Nat.le_ceil X
  have hceil : (u : ℝ) < X + 1 := Nat.ceil_lt_add_one (zero_le_one.trans hX)
  have hup : (u : ℝ) ≤ 2 * X := by linarith only [hceil, hX]
  have hu : 1 ≤ u := by exact_mod_cast hX.trans hlo
  have hu' : (0 : ℝ) < u := zero_lt_one.trans_le (hX.trans hlo)
  have hcube : A ^ 3 = T := by
    simpa [A, one_div] using Real.rpow_inv_natCast_pow hTp.le (by decide : 3 ≠ 0)
  have hA : A ≤ T ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hB : B ≤ T ^ (1 / 2 : ℝ) := by
    dsimp [B]
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [Real.log_rpow, Real.log_mul]
    linarith [Real.log_le_log hRp hRT]
  have hXroot := max_le hA hB
  have hsquare : (T ^ (1 / 2 : ℝ)) ^ 2 = T := by
    simpa [one_div] using Real.rpow_inv_natCast_pow hTp.le (by decide : 2 ≠ 0)
  have hterm : R ^ 2 * T ≤ R ^ (7 / 4 : ℝ) * T ^ (3 / 4 : ℝ) * B := by
    dsimp [B]
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [Real.log_rpow, Real.log_pow, Real.log_mul]
    linarith
  refine ⟨hu, ?_, ?_, (div_le_iff₀ hu').mpr ?_, ?_⟩
  · exact hcube.ge.trans
      (pow_le_pow_left₀ (by dsimp [A]; positivity) ((le_max_left A B).trans hlo) 3)
  · have huRoot : (u : ℝ) ≤ 2 * T ^ (1 / 2 : ℝ) :=
      hup.trans (mul_le_mul_of_nonneg_left hXroot (by norm_num))
    have hsq := pow_le_pow_left₀ hu'.le huRoot 2
    nlinarith only [hsq, hsquare]
  · exact hterm.trans (mul_le_mul_of_nonneg_left ((le_max_right A B).trans hlo) (by positivity))
  · let V := max (R*T) (R^(7/4 : ℝ)*T^(3/4 : ℝ))
    have hV : 0 < V := (mul_pos hRp hTp).trans_le (le_max_left _ _)
    have h₁ := Real.log_le_log (mul_pos hRp hTp) (le_max_left (R*T) (R^(7/4 : ℝ)*T^(3/4 : ℝ)))
    have h₂ := Real.log_le_log (by positivity : 0 < R^(7/4 : ℝ)*T^(3/4 : ℝ))
      (le_max_right (R*T) (R^(7/4 : ℝ)*T^(3/4 : ℝ)))
    change _ ≤ Real.log V at h₁ h₂
    have hXterm : X * R^(3/2 : ℝ) * T^(1/2 : ℝ) ≤ V := by
      rcases le_total A B with h | h
      · rw [show X = B from max_eq_right h]
        dsimp [B]
        apply (Real.log_le_log_iff (by positivity) hV).mp
        simp (disch := positivity) only [Real.log_mul, Real.log_rpow] at h₂ ⊢
        linarith only [h₂]
      · rw [show X = A from max_eq_left h]
        dsimp [A]
        apply (Real.log_le_log_iff (by positivity) hV).mp
        simp (disch := positivity) only [Real.log_mul, Real.log_rpow] at h₁ h₂ ⊢
        linarith only [h₁, h₂]
    calc
      _ ≤ (2*X) * R^(3/2 : ℝ) * T^(1/2 : ℝ) := by gcongr
      _ = 2 * (X * R^(3/2 : ℝ) * T^(1/2 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hXterm (by norm_num)

/-- The squared maximum of the divisor counts up to `u² ≤ 4T` costs at most `K T^ε`. -/
theorem maxDivisorsToSquare_sq_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (u : ℕ) (T : ℝ), 1 ≤ u → 1 ≤ T → (u : ℝ)^2 ≤ 4*T →
      (maxDivisorsToSquare u : ℝ)^2 ≤ K*T^ε := by
  obtain ⟨C, hC, hdiv⟩ := card_divisors_le_const_mul_rpow_of_pos (half_pos hε)
  have hC2 : 1 ≤ C^2 := by nlinarith [sq_nonneg (C-1)]
  refine ⟨C^2 * (4 : ℝ)^ε,
    one_le_mul_of_one_le_of_one_le hC2 (Real.one_le_rpow (by norm_num) hε.le), ?_⟩
  intro u T hu hT hcut
  have hs : (Finset.Icc 1 (u^2)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_pow 2 u hu⟩⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup _ hs (fun k : ℕ ↦ k.divisors.card)
  obtain ⟨hk1, hku⟩ := Finset.mem_Icc.mp hk
  have hkT : (k : ℝ) ≤ 4*T := (show (k : ℝ) ≤ (u : ℝ)^2 by exact_mod_cast hku).trans hcut
  have hexp : ε/2 * (2 : ℕ) = ε := by push_cast; ring
  rw [show maxDivisorsToSquare u = k.divisors.card from hmax]
  calc
    _ ≤ (C * (k : ℝ)^(ε/2))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv k hk1) 2
    _ = C^2 * (k : ℝ)^ε := by rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg k), hexp]
    _ ≤ C^2 * (4*T)^ε := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg k) hkT hε.le) (sq_nonneg _)
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by linarith : 0 ≤ T)]; ring

/-- Substitute the long-polynomial seed into the short-polynomial square-root recurrence. -/
theorem sparse_square_seed_substitution {n r t u D C Y W : ℝ}
    (hn : 0 ≤ n) (hr : 0 ≤ r) (ht : 0 ≤ t) (hu : 0 < u)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hY : 0 ≤ Y)
    (hseed : Y ≤ 858 * u^4 * r^2 + C^2 * u^2 * r * t * D^2)
    (hrec : W ≤ 416 * n^2 * r^2 + 13 * (n/u) * (t*r^2) +
      C * (n/u) * D * Real.sqrt (r*t*Y)) :
    W ≤ 416 * n^2 * r^2 + 13 * n * (r^2*t/u) +
      C * Real.sqrt 858 * n * (u*r^(3/2 : ℝ)*t^(1/2 : ℝ)) * D +
      C^2 * n * r * t * D^2 := by
  let A := Real.sqrt 858 * u^2 * r * Real.sqrt (r*t)
  let B := C * u * r * t * D
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsq : r*t * (858 * u^4 * r^2 + C^2 * u^2 * r * t * D^2) = A^2 + B^2 := by
    dsimp [A, B]
    simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 858),
      Real.sq_sqrt (mul_nonneg hr ht)]
    ring
  have hroot : Real.sqrt (r*t*Y) ≤ A + B := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg hA hB)).mp
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg hr ht) hY)]
    calc
      _ ≤ r*t * (858 * u^4 * r^2 + C^2 * u^2 * r * t * D^2) :=
        mul_le_mul_of_nonneg_left hseed (mul_nonneg hr ht)
      _ = _ := hsq
      _ ≤ (A + B)^2 := by nlinarith only [mul_nonneg hA hB]
  have hpower : r^(3/2 : ℝ) * t^(1/2 : ℝ) = r * Real.sqrt (r*t) := by
    rw [Real.sqrt_mul hr, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← mul_assoc,
      ← Real.rpow_one_add' hr (by norm_num : (1 : ℝ) + 1/2 ≠ 0)]
    norm_num
  calc
    W ≤ _ := hrec
    _ ≤ 416 * n^2 * r^2 + 13 * (n/u) * (t*r^2) + C * (n/u) * D * (A+B) := by
      have hcoeff : 0 ≤ C * (n/u) * D := by positivity
      exact add_le_add_right (mul_le_mul_of_nonneg_left hroot hcoeff) _
    _ = _ := by
      rw [mul_assoc u, hpower]
      dsimp [A, B]
      field_simp
      ring

private theorem absorb_sparse_errors {W A n X Y U V D C Q K F : ℝ}
    (hn : 0 ≤ n) (hU : 0 ≤ U) (hV : 0 ≤ V) (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hD : 1 ≤ D) (hK : 1 ≤ K) (hF : 1 ≤ F)
    (hdiv : D^2 ≤ K*F) (hX : X ≤ V) (hY : Y ≤ 2*max U V)
    (hW : W ≤ A + 13*n*X + C*Q*n*Y*D + C^2*n*U*D^2) :
    W ≤ A + ((13+2*C*Q+C^2)*K)*F*(n*U+n*V) := by
  have hD₀ : 0 ≤ D := by linarith
  have hKF : 1 ≤ K*F := one_le_mul_of_one_le_of_one_le hK hF
  have hD' : D ≤ K*F := (show D ≤ D^2 by nlinarith only [mul_nonneg hD₀ (sub_nonneg.mpr hD)]).trans hdiv
  have hV' : X ≤ U+V := by linarith
  have hY' : Y ≤ 2*(U+V) := hY.trans (mul_le_mul_of_nonneg_left
    (max_le (by linarith) (by linarith)) (by norm_num))
  have h1 : 13*n*X ≤ 13*n*(U+V)*(K*F) := by
    calc
      _ ≤ 13*n*(U+V) := mul_le_mul_of_nonneg_left hV' (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hKF
  have h2 : C*Q*n*Y*D ≤ C*Q*n*(2*(U+V))*(K*F) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hY' (by positivity)) hD' hD₀ (by positivity)
  have h3 : C^2*n*U*D^2 ≤ C^2*n*(U+V)*(K*F) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : U ≤ U+V) (by positivity))
      hdiv (sq_nonneg _) (by positivity)
  nlinarith only [hW,h1,h2,h3]

/-- Unconditional sparse product mean square, with no epsilon loss on its first term. -/
theorem sparse_dirichlet_product_mean_square {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : Finset ℕ) (N : ℕ) (a b : ℕ → ℂ) (T : ℝ),
      1 ≤ T → (∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ T) →
      (∀ m ∈ M, ‖a m‖ ≤ 1) → (∀ n ∈ Finset.Icc 1 N, ‖b n‖ ≤ 1) →
      (∫ t in 0..T, ‖dirichletOn M a t * dirichletOn (Finset.Icc 1 N) b t‖^2) ≤
        416*(N : ℝ)^2*(M.card : ℝ)^2 + K*T^ε*
          ((N : ℝ)*((M.card : ℝ)*T) +
            (N : ℝ)*((M.card : ℝ)^(7/4 : ℝ)*T^(3/4 : ℝ))) := by
  obtain ⟨K,hK,hloss⟩ := maxDivisorsToSquare_sq_le_rpow hε
  let C := 13*Real.pi^3*Real.sqrt 273
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK' : 0 ≤ K := by linarith
  refine ⟨(13+2*C*Real.sqrt 858+C^2)*K, by positivity, ?_⟩
  intro M N a b T hT hM ha hb
  have hT₀ : 0 < T := by linarith
  by_cases hne : M.Nonempty
  · let R : ℝ := M.card
    have hR : 1 ≤ R := by
      dsimp only [R]
      exact_mod_cast (Finset.card_pos.mpr hne : 1 ≤ M.card)
    have hMsub : M ⊆ Finset.Icc 1 ⌊T⌋₊ := fun m hm ↦ Finset.mem_Icc.mpr
      ⟨(hM m hm).1, Nat.le_floor (hM m hm).2⟩
    have hcard : M.card ≤ ⌊T⌋₊ := by simpa using Finset.card_le_card hMsub
    have hRT : R ≤ T := (show (M.card : ℝ) ≤ (⌊T⌋₊ : ℕ) by exact_mod_cast hcard).trans (Nat.floor_le hT₀.le)
    let u := twoLengthCutoff R T
    obtain ⟨hu,hu₃,hu₂,hcut₁,hcut₂⟩ := twoLengthCutoff_bounds hR hRT
    let D : ℝ := maxDivisorsToSquare u
    have hD : 1 ≤ D := by
      dsimp only [D]
      have hk : 1 ∈ Finset.Icc 1 (u^2) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_pow 2 u hu⟩
      have hm := Finset.le_sup (f := fun k : ℕ ↦ k.divisors.card) hk
      simp only [Nat.divisors_one, Finset.card_singleton] at hm
      exact_mod_cast hm
    have hE : 0 ≤ nearProductEnergy M (u^2) T :=
      intervalIntegral.integral_nonneg hT₀.le fun t _ ↦ sq_nonneg _
    have hseed := nearProductEnergy_square_seed M u hu hT₀ hM hu₃
    have hrec := dirichlet_product_integral_normalized_recurrence M N u hu a b hT₀ hM ha hb
    have hmain := sparse_square_seed_substitution (Nat.cast_nonneg N) (show 0 ≤ R by linarith)
      hT₀.le (Nat.cast_pos.mpr hu) (show 0 ≤ D by linarith) hC hE hseed hrec
    apply absorb_sparse_errors (X := R^2*T/(u : ℝ))
      (Y := (u : ℝ)*R^(3/2 : ℝ)*T^(1/2 : ℝ)) (D := D)
      (Nat.cast_nonneg N) (by positivity) (by positivity) hC (Real.sqrt_nonneg _) hD hK
      (Real.one_le_rpow hT hε.le) (hloss u T hu hT hu₂) hcut₁ hcut₂
    simpa only [mul_assoc] using hmain
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    subst M
    simp only [dirichletOn, Finset.sum_empty, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0),
      intervalIntegral.integral_zero]
    positivity

/-- The full sparse mean-square bound with an arbitrary common bound on the initial coefficients. -/
theorem sparse_dirichlet_product_mean_square_scaled {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : Finset ℕ) (N : ℕ) (a b : ℕ → ℂ) (T Q : ℝ),
      1 ≤ T → 0 ≤ Q → (∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ T) →
      (∀ m ∈ M, ‖a m‖ ≤ 1) → (∀ n ∈ Finset.Icc 1 N, ‖b n‖ ≤ Q) →
      (∫ t in 0..T, ‖dirichletOn M a t * dirichletOn (Finset.Icc 1 N) b t‖^2) ≤
        Q^2 * (416*(N : ℝ)^2*(M.card : ℝ)^2 + K*T^ε*
          ((N : ℝ)*((M.card : ℝ)*T) +
            (N : ℝ)*((M.card : ℝ)^(7/4 : ℝ)*T^(3/4 : ℝ)))) := by
  obtain ⟨K, hK, hbound⟩ := sparse_dirichlet_product_mean_square hε
  refine ⟨K, hK, ?_⟩
  intro M N a b T Q hT hQ hM ha hb
  rcases hQ.eq_or_lt with hzero | hpos
  · subst Q
    have hpoly (t : ℝ) : dirichletOn (Finset.Icc 1 N) b t = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      simp [norm_le_zero_iff.mp (hb n hn)]
    simp_rw [hpoly]
    simp
  · let v (n : ℕ) := b n / (Q : ℂ)
    have hnormQ : ‖(Q : ℂ)‖ = Q := by simp [abs_of_pos hpos]
    have hQne : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hv (n : ℕ) (hn : n ∈ Finset.Icc 1 N) : ‖v n‖ ≤ 1 := by
      change ‖b n / (Q : ℂ)‖ ≤ 1
      rw [norm_div, hnormQ, div_le_iff₀ hpos, one_mul]
      exact hb n hn
    have hpoly (t : ℝ) : dirichletOn (Finset.Icc 1 N) b t =
        (Q : ℂ) * dirichletOn (Finset.Icc 1 N) v t := by
      simp only [dirichletOn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [v]
      field_simp [hQne]
    have hscale (t : ℝ) :
        ‖dirichletOn M a t * dirichletOn (Finset.Icc 1 N) b t‖^2 =
          Q^2 * ‖dirichletOn M a t * dirichletOn (Finset.Icc 1 N) v t‖^2 := by
      rw [hpoly, mul_left_comm, norm_mul, hnormQ, mul_pow]
    simp_rw [hscale]
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hbound M N a v T hT hM ha hv) (sq_nonneg Q)

/-- If `|M|^3 ≤ T`, the second error term is at most the first. -/
theorem sparse_dirichlet_product_mean_square_scaled_small_support {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : Finset ℕ) (N : ℕ) (a b : ℕ → ℂ) (T Q : ℝ),
      1 ≤ T → 0 ≤ Q → (M.card : ℝ)^3 ≤ T → (∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ T) →
      (∀ m ∈ M, ‖a m‖ ≤ 1) → (∀ n ∈ Finset.Icc 1 N, ‖b n‖ ≤ Q) →
      (∫ t in 0..T, ‖dirichletOn M a t * dirichletOn (Finset.Icc 1 N) b t‖^2) ≤
        Q^2 * (416*(N : ℝ)^2*(M.card : ℝ)^2 + K*T^ε*((N : ℝ)*((M.card : ℝ)*T))) := by
  obtain ⟨K, hK, hbound⟩ := sparse_dirichlet_product_mean_square_scaled hε
  refine ⟨2*K, by positivity, ?_⟩
  intro M N a b T Q hT hQ hsmall hM ha hb
  let R : ℝ := M.card
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hV : R^(7/4 : ℝ)*T^(3/4 : ℝ) ≤ R*T := by
    rcases (show 0 ≤ R from Nat.cast_nonneg M.card).eq_or_lt with hzero | hpos
    · have hz : R = 0 := hzero.symm
      simp [hz, Real.zero_rpow (by norm_num : (7/4 : ℝ) ≠ 0)]
    · change 0 < R at hpos
      have hlog := Real.log_le_log (pow_pos hpos 3) hsmall
      apply (Real.log_le_log_iff (by positivity) (mul_pos hpos hTp)).mp
      norm_num only [Real.log_pow, Nat.cast_ofNat] at hlog
      simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
      linarith only [hlog]
  apply (hbound M N a b T Q hT hQ hM ha hb).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg Q)
  apply add_le_add le_rfl
  calc
    K*T^ε*((N : ℝ)*(R*T) + (N : ℝ)*(R^(7/4 : ℝ)*T^(3/4 : ℝ))) ≤
        K*T^ε*((N : ℝ)*(R*T) + (N : ℝ)*(R*T)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg N))) (by positivity)
    _ = _ := by ring

end Andrica
