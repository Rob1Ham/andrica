import Andrica.Tasks.A1_02d_NearProducts
import Andrica.Tasks.A1_03g_TentUpper
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

namespace Andrica

/-- Finite Dirichlet polynomial on a given integer support, at imaginary height t. -/
noncomputable def dirichletOn (s : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ s, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)

/-- Positive-model mean square on a sparse support times an initial interval. -/
noncomputable def nearProductEnergy (M : Finset ℕ) (N : ℕ) (T : ℝ) : ℝ :=
  ∫ t in 0..T, ‖dirichletOn M (fun _ ↦ 1) t *
    dirichletOn (Finset.Icc 1 N) (fun _ ↦ 1) t‖^2

private noncomputable def productFrequency (p : ℕ × ℕ) : ℝ := -Real.log (p.1*p.2 : ℕ)

private theorem dirichlet_product_eq (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m)
    (N : ℕ) (a b : ℕ → ℂ) (t : ℝ) :
    dirichletOn M a t * dirichletOn (Finset.Icc 1 N) b t =
      freqPoly (M ×ˢ Finset.Icc 1 N) (fun p ↦ a p.1 * b p.2) productFrequency t := by
  classical
  simp only [dirichletOn, freqPoly, Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ ?_
  have hmn : m*n ≠ 0 := (Nat.mul_pos (hM m hm) (Finset.mem_Icc.mp hn).1).ne'
  have hphase : (m : ℂ)^(-(t : ℂ)*Complex.I) * (n : ℂ)^(-(t : ℂ)*Complex.I) =
      Complex.exp (((t*productFrequency (m,n) : ℝ) : ℂ)*Complex.I) := by
    rw [← Complex.natCast_mul_natCast_cpow, ← Nat.cast_mul,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hmn), ← Complex.natCast_log]
    unfold productFrequency
    push_cast
    congr 1
    ring
  calc
    _ = (a m * b n) * ((m : ℂ)^(-(t : ℂ)*Complex.I) *
        (n : ℂ)^(-(t : ℂ)*Complex.I)) := by ring
    _ = _ := by rw [hphase]

private theorem nearFreqMass_ones_eq (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m)
    (N : ℕ) (T : ℝ) :
    nearFreqMass (M ×ˢ Finset.Icc 1 N) (fun _ ↦ 1) productFrequency T =
      (nearProductCount M N T : ℝ) := by
  classical
  simp only [nearFreqMass, Finset.sum_product, one_mul, nearProductCount, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp only [nearProductPairs, Finset.natCast_card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun r hr ↦ ?_
  have ha : (m : ℝ)*n ≠ 0 := by exact_mod_cast (Nat.mul_pos (hM _ hm) (Finset.mem_Icc.mp hn).1).ne'
  have hb : (l : ℝ)*r ≠ 0 := by exact_mod_cast (Nat.mul_pos (hM _ hl) (Finset.mem_Icc.mp hr).1).ne'
  simp only [productFrequency, Nat.cast_mul, Real.log_div ha hb, neg_sub_neg, abs_sub_comm]

theorem dirichlet_product_integral_le_nearProductCount
    (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (N : ℕ)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ M, ‖a m‖ ≤ 1)
    (hb : ∀ n ∈ Finset.Icc 1 N, ‖b n‖ ≤ 1) {T : ℝ} (hT : 0 < T) :
    (∫ t in 0..T, ‖dirichletOn M a t * dirichletOn (Finset.Icc 1 N) b t‖^2) ≤
      13 * T * nearProductCount M N T := by
  classical
  let s := M ×ˢ Finset.Icc 1 N
  let c := fun p : ℕ × ℕ ↦ a p.1 * b p.2
  have hnorm (p) (hp : p ∈ s) : ‖c p‖ ≤ 1 := by
    obtain ⟨hm,hn⟩ := Finset.mem_product.mp hp
    simpa [c, norm_mul] using mul_le_mul (ha _ hm) (hb _ hn) (norm_nonneg _) zero_le_one
  have hm : nearFreqMass s (fun p ↦ ‖c p‖) productFrequency T ≤
      nearFreqMass s (fun _ ↦ 1) productFrequency T := by
    unfold nearFreqMass
    refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ ?_
    split_ifs
    · exact mul_le_mul (hnorm _ hp) (hnorm _ hq) (norm_nonneg _) zero_le_one
    · rfl
  rw [← nearFreqMass_ones_eq M hM N T]
  simp_rw [dirichlet_product_eq M hM N a b]
  exact (integral_norm_freqPoly_sq_le s c productFrequency hT).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))

theorem nearProductCount_le_energy (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (N : ℕ)
    {T : ℝ} (hT : 0 < T) :
    T * nearProductCount M N T ≤ Real.pi^2 * nearProductEnergy M N T := by
  classical
  rw [← nearFreqMass_ones_eq M hM N T]
  unfold nearProductEnergy
  simp_rw [dirichlet_product_eq M hM N]
  simpa only [one_mul, Complex.ofReal_one] using
    nearFreqMass_le_integral (M ×ˢ Finset.Icc 1 N) (fun _ ↦ 1) productFrequency
      (fun _ _ ↦ zero_le_one) hT

end Andrica
