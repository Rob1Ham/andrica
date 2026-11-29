import Andrica.NearProductMeanSquare
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Andrica.DirichletPolyMVT
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Square-root recurrence for Dirichlet product mean squares

Time-domain Cauchy–Schwarz, the ordinary mean-value theorem and the divisor
multiplicities of the squared shorter polynomial give a recurrence involving
the positive-model integral at the squared cutoff.
-/

namespace Andrica

/-- Enlarging the length keeps every pair counted at the shorter length. -/
theorem nearProductCount_mono_length (M : Finset ℕ) {N N' : ℕ} (h : N ≤ N') (T : ℝ) :
    nearProductCount M N T ≤ nearProductCount M N' T := by
  classical
  unfold nearProductCount
  refine Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦
    Finset.card_le_card ?_
  intro p hp
  simp only [nearProductPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
  obtain ⟨⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩, hclose⟩ := hp
  exact ⟨⟨⟨hx, hx'.trans h⟩, ⟨hy, hy'.trans h⟩⟩, hclose⟩

/-- Compare two positive-model energies through their near-product counts. -/
theorem nearProductEnergy_cutoff_le (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m)
    {N N' : ℕ} (h : N ≤ N') {T : ℝ} (hT : 0 < T) :
    nearProductEnergy M N T ≤ (13 * Real.pi^2) * nearProductEnergy M N' T := by
  have hcount : (nearProductCount M N T : ℝ) ≤ nearProductCount M N' T := by
    exact_mod_cast nearProductCount_mono_length M h T
  calc
    nearProductEnergy M N T ≤ 13 * T * nearProductCount M N T :=
      dirichlet_product_integral_le_nearProductCount M hM N (fun _ ↦ 1) (fun _ ↦ 1)
        (by simp) (by simp) hT
    _ ≤ 13 * T * nearProductCount M N' T :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = 13 * (T * nearProductCount M N' T) := by ring
    _ ≤ 13 * (Real.pi^2 * nearProductEnergy M N' T) :=
      mul_le_mul_of_nonneg_left (nearProductCount_le_energy M hM N' hT) (by norm_num)
    _ = _ := by ring

/-- The number of ordered factorizations of `k` with both factors in `[1,N]`. -/
def boundedProductMultiplicity (N k : ℕ) : ℕ :=
  (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p : ℕ × ℕ ↦ p.1 * p.2 = k)).card

theorem boundedProductMultiplicity_le_divisors (N k : ℕ) (hk : 0 < k) :
    boundedProductMultiplicity N k ≤ k.divisors.card := by
  calc
    boundedProductMultiplicity N k ≤ k.divisorsAntidiagonal.card :=
      Finset.card_le_card fun p hp ↦ Nat.mem_divisorsAntidiagonal.mpr
        ⟨(Finset.mem_filter.mp hp).2, hk.ne'⟩
    _ = _ := by rw [← Nat.map_div_right_divisors, Finset.card_map]

/-- Squaring the positive initial polynomial counts all ordered factorizations. -/
theorem dirichletOn_Icc_ones_sq (N : ℕ) (t : ℝ) :
    (dirichletOn (Finset.Icc 1 N) (fun _ ↦ 1) t)^2 =
      dirichletOn (Finset.Icc 1 (N^2)) (fun k ↦ (boundedProductMultiplicity N k : ℂ)) t := by
  let s := Finset.Icc 1 N
  let pairs := s ×ˢ s
  let f (k : ℕ) := (k : ℂ) ^ (-(t : ℂ) * Complex.I)
  have hmul (a b : ℕ) : f a * f b = f (a * b) := by
    dsimp only [f]
    rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  have hmaps : ∀ p ∈ pairs, p.1 * p.2 ∈ Finset.Icc 1 (N^2) := by
    intro p hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    obtain ⟨ha₁, haN⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb₁, hbN⟩ := Finset.mem_Icc.mp hb
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos ha₁ hb₁, by simpa [sq] using Nat.mul_le_mul haN hbN⟩
  simp only [dirichletOn, one_mul]
  change (∑ n ∈ s, f n)^2 = ∑ k ∈ Finset.Icc 1 (N^2), (boundedProductMultiplicity N k : ℂ) * f k
  calc
    _ = ∑ p ∈ pairs, f (p.1 * p.2) := by
      rw [sq, Finset.sum_mul_sum]
      simp only [pairs, Finset.sum_product, hmul]
    _ = ∑ k ∈ Finset.Icc 1 (N^2), ∑ _ ∈ pairs.filter (fun p ↦ p.1 * p.2 = k), f k :=
      (Finset.sum_fiberwise_of_maps_to' hmaps f).symm
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, boundedProductMultiplicity, pairs, s]

private theorem integral_mul_sq_le_integrals {T : ℝ} (hT : 0 ≤ T)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t in 0..T, f t * g t)^2 ≤
      (∫ t in 0..T, (f t)^2) * ∫ t in 0..T, (g t)^2 := by
  let A := ∫ t in 0..T, (f t)^2
  let B := ∫ t in 0..T, f t * g t
  let C := ∫ t in 0..T, (g t)^2
  have hquad (x : ℝ) : 0 ≤ A * (x*x) + (2*B)*x + C := by
    have hid : (∫ t in 0..T, (x*f t+g t)^2) = A*(x*x) + (2*B)*x + C := by
      have hpoint (t : ℝ) : (x*f t+g t)^2 =
          (x*x)*(f t)^2 + (2*x)*(f t*g t) + (g t)^2 := by ring
      let U := fun t ↦ (x*x)*(f t)^2
      let V := fun t ↦ (2*x)*(f t*g t)
      have hU : Continuous U := continuous_const.mul (hf.pow 2)
      have hV : Continuous V := continuous_const.mul (hf.mul hg)
      have hUV : Continuous (fun t ↦ U t + V t) := hU.add hV
      have hgs : Continuous (fun t ↦ (g t)^2) := hg.pow 2
      simp_rw [hpoint]
      change (∫ t in 0..T, (U t + V t) + (g t)^2) = _
      rw [intervalIntegral.integral_add (hUV.intervalIntegrable ..) (hgs.intervalIntegrable ..),
        intervalIntegral.integral_add (hU.intervalIntegrable ..) (hV.intervalIntegrable ..)]
      dsimp only [U,V]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp only [A,B,C]
      ring
    rw [← hid]
    exact intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg _
  have h := discrim_le_zero hquad
  change B^2 ≤ A*C
  unfold discrim at h
  nlinarith only [h]

/-- Time-domain Cauchy–Schwarz for a product of two continuous polynomials. -/
theorem intervalIntegral_product_energy_sq_le {T : ℝ} (hT : 0 ≤ T)
    {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G) :
    (∫ t in 0..T, ‖F t * G t‖^2)^2 ≤
       (∫ t in 0..T, ‖F t‖^2) * ∫ t in 0..T, ‖F t * (G t)^2‖^2 := by
  let f := fun t ↦ ‖F t‖
  let g := fun t ↦ ‖F t * (G t)^2‖
  have hg : Continuous g := (hF.mul (hG.pow 2)).norm
  have hpoint (t : ℝ) : ‖F t * G t‖^2 = f t * g t := by
    simp only [f, g, norm_mul, norm_pow]
    ring
  simp_rw [hpoint]
  exact integral_mul_sq_le_integrals (f := f) (g := g) hT hF.norm hg

/-- A finite Dirichlet polynomial supported on positive integers is continuous in height. -/
theorem dirichletOn_continuous (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (a : ℕ → ℂ) :
    Continuous (dirichletOn M a) := by
  unfold dirichletOn
  apply continuous_finsetSum
  intro m hm
  apply continuous_const.mul
  apply (continuous_const_cpow' (by exact_mod_cast (hM m hm).ne' : (m : ℂ) ≠ 0)).comp
  fun_prop

/-- The ordinary mean-square bound on an arbitrary sparse support in `[1,T]`. -/
theorem dirichletOn_integral_le (M : Finset ℕ) (a : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
    (hM : ∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ T) (ha : ∀ m ∈ M, ‖a m‖ ≤ 1) :
    (∫ t in 0..T, ‖dirichletOn M a t‖^2) ≤ 21 * T * (M.card : ℝ) := by
  classical
  let N := ⌊T⌋₊
  let b : ℕ → ℂ := fun m ↦ if m ∈ M then a m else 0
  have hMN : M ⊆ Finset.Icc 1 N := by
    intro m hm
    exact Finset.mem_Icc.mpr ⟨(hM m hm).1, Nat.le_floor (hM m hm).2⟩
  have hpoly (t : ℝ) : dirichletOn M a t =
      ∑ m ∈ Finset.Icc 1 N, b m * (m : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    calc
      _ = ∑ m ∈ M, b m * (m : ℂ) ^ (-(t : ℂ) * Complex.I) :=
        Finset.sum_congr rfl fun m hm ↦ by simp [b, hm]
      _ = _ := Finset.sum_subset hMN fun m _ hm ↦ by simp [b, hm]
  have hsq : ∑ m ∈ Finset.Icc 1 N, ‖b m‖ ^ 2 ≤ (M.card : ℝ) := by
    calc
      _ = ∑ m ∈ M, ‖b m‖ ^ 2 :=
        (Finset.sum_subset hMN fun m _ hm ↦ by simp [b, hm]).symm
      _ ≤ ∑ m ∈ M, (1 : ℝ) := Finset.sum_le_sum fun m hm ↦ by
        simpa [b, hm] using (sq_le_sq₀ (norm_nonneg (a m)) zero_le_one).mpr (ha m hm)
      _ = _ := by simp
  have hN : (N : ℝ) ≤ T := Nat.floor_le hT.le
  simp_rw [hpoly]
  calc
    _ ≤ (T + 20 * N) * ∑ m ∈ Finset.Icc 1 N, ‖b m‖ ^ 2 :=
      dirichletPoly_integral_norm_sq_le hT.le N b
    _ ≤ (21 * T) * (M.card : ℝ) :=
      mul_le_mul (by linarith) hsq (by positivity) (by positivity)

/-- The squared initial polynomial is controlled by the positive model at length
`N²` and the maximum of its ordered-factorization coefficients. -/
theorem positive_product_fourth_integral_le
    (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (N : ℕ) (_hN : 1 ≤ N)
    {T D : ℝ} (hT : 0 < T) (hD : 0 < D)
    (hmult : ∀ k ∈ Finset.Icc 1 (N^2), (boundedProductMultiplicity N k : ℝ) ≤ D) :
    (∫ t in 0..T, ‖dirichletOn M (fun _ ↦ 1) t *
      (dirichletOn (Finset.Icc 1 N) (fun _ ↦ 1) t)^2‖^2) ≤
      13 * Real.pi^2 * D^2 * nearProductEnergy M (N^2) T := by
  let s := Finset.Icc 1 (N^2)
  let b (k : ℕ) : ℂ := (boundedProductMultiplicity N k : ℂ) / D
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hb (k : ℕ) (hk : k ∈ s) : ‖b k‖ ≤ 1 := by
    rw [show b k = (boundedProductMultiplicity N k : ℂ) / D from rfl,
      norm_div, Complex.norm_natCast, Complex.norm_of_nonneg hD.le]
    exact (div_le_one hD).mpr (hmult k hk)
  have hscale (t : ℝ) : (dirichletOn (Finset.Icc 1 N) (fun _ ↦ 1) t)^2 =
      (D : ℂ) * dirichletOn s b t := by
    rw [dirichletOn_Icc_ones_sq]
    simp only [dirichletOn, Finset.mul_sum, s]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [b]
    field_simp [hDc]
  have hpoint (t : ℝ) :
      ‖dirichletOn M (fun _ ↦ 1) t * (dirichletOn (Finset.Icc 1 N) (fun _ ↦ 1) t)^2‖^2 =
        D^2 * ‖dirichletOn M (fun _ ↦ 1) t * dirichletOn s b t‖^2 := by
    rw [hscale, mul_left_comm (dirichletOn M _ t) (D : ℂ), norm_mul,
      Complex.norm_of_nonneg hD.le, mul_pow]
  have hu := dirichlet_product_integral_le_nearProductCount M hM (N^2)
    (fun _ ↦ 1) b (fun _ _ ↦ by simp) hb hT
  have hr := nearProductCount_le_energy M hM (N^2) hT
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul]
  calc
    _ ≤ D^2 * (13 * T * nearProductCount M (N^2) T) :=
      mul_le_mul_of_nonneg_left hu (sq_nonneg D)
    _ = (13 * D^2) * (T * nearProductCount M (N^2) T) := by ring
    _ ≤ (13 * D^2) * (Real.pi^2 * nearProductEnergy M (N^2) T) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

/-- The largest divisor count at any positive integer up to the squared cutoff. -/
def maxDivisorsToSquare (N : ℕ) : ℕ :=
  (Finset.Icc 1 (N^2)).sup fun k ↦ k.divisors.card

/-- The shorter positive-model energy is controlled by the energy at the squared cutoff. -/
theorem nearProductEnergy_le_sqrt_squared_length
    (M : Finset ℕ) (N : ℕ) (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hM : ∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ T) :
    nearProductEnergy M N T ≤ Real.sqrt ((21*T*(M.card : ℝ)) *
      (13*Real.pi^2*(maxDivisorsToSquare N : ℝ)^2 * nearProductEnergy M (N^2) T)) := by
  let D : ℝ := maxDivisorsToSquare N
  have hpos : ∀ m ∈ M, 0 < m := fun m hm ↦ (hM m hm).1
  have hdiv {k : ℕ} (hk : k ∈ Finset.Icc 1 (N^2)) : k.divisors.card ≤ maxDivisorsToSquare N :=
    Finset.le_sup (f := fun u : ℕ ↦ u.divisors.card) hk
  have hD : 0 < D := by
    have h₁ := hdiv (k := 1) (Finset.mem_Icc.mpr ⟨le_rfl, by simpa using Nat.one_le_pow 2 N hN⟩)
    simp only [Nat.divisors_one, Finset.card_singleton] at h₁
    dsimp only [D]
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one h₁)
  have hmult (k : ℕ) (hk : k ∈ Finset.Icc 1 (N^2)) : (boundedProductMultiplicity N k : ℝ) ≤ D := by
    dsimp only [D]
    exact_mod_cast (boundedProductMultiplicity_le_divisors N k (Finset.mem_Icc.mp hk).1).trans (hdiv hk)
  let F := dirichletOn M (fun _ ↦ 1)
  let G := dirichletOn (Finset.Icc 1 N) (fun _ ↦ 1)
  have hF : Continuous F := dirichletOn_continuous M hpos _
  have hG : Continuous G := dirichletOn_continuous _ (fun _ hk ↦ (Finset.mem_Icc.mp hk).1) _
  have hs := dirichletOn_integral_le M (fun _ ↦ 1) hT hM (by simp)
  have hf := positive_product_fourth_integral_le M hpos N hN (D := D) hT hD hmult
  have hfourth : 0 ≤ ∫ t in 0..T, ‖F t * (G t)^2‖^2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  apply Real.le_sqrt_of_sq_le
  exact (intervalIntegral_product_energy_sq_le hT.le hF hG).trans
    (mul_le_mul hs hf hfourth (by positivity))

/-- Heath-Brown's square-root recurrence (15) in terms of the actual divisor maximum. -/
theorem dirichlet_product_integral_sqrt_recurrence
    (M : Finset ℕ) (N N₀ : ℕ) (hN₀ : 0 < N₀) (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
    (hM : ∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ T)
    (ha : ∀ m ∈ M, ‖a m‖ ≤ 1) (hb : ∀ n ∈ Finset.Icc 1 N, ‖b n‖ ≤ 1) :
    (∫ t in 0..T, ‖dirichletOn M a t * dirichletOn (Finset.Icc 1 N) b t‖^2) ≤
      416*(N : ℝ)^2*(M.card : ℝ)^2 + 13*((N : ℝ)/N₀) *
      (T*(M.card : ℝ)^2 + Real.pi^2 * Real.sqrt ((21*T*(M.card : ℝ)) *
        (13*Real.pi^2*(maxDivisorsToSquare N₀ : ℝ)^2 * nearProductEnergy M (N₀^2) T))) := by
  apply (dirichlet_product_integral_length_reduction M (fun m hm ↦ (hM m hm).1)
    N N₀ hN₀ a b ha hb hT).trans
  gcongr
  exact nearProductEnergy_le_sqrt_squared_length M N₀ hN₀ hT hM

end Andrica
