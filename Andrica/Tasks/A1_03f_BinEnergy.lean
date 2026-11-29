import Andrica.Tasks.A1_03d_BinKernel
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Andrica

/-- The bin matrix has quadratic form at most 13/4 times the sum of squared bin masses. -/
theorem tentBin_quadratic_le {ι : Type*} (s : Finset ι) (b : ι → ℤ) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, ∑ j ∈ s, (w i * w j) * tentBinKernel (b i-b j).natAbs) ≤
      (13/4 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, if b i = b j then w i*w j else 0 := by
  classical
  let bins := s.image b
  let mass (k : ℤ) := ∑ i ∈ s, if b i = k then w i else 0
  let K (k l : ℤ) := tentBinKernel (k-l).natAbs
  have hmass (k : ℤ) : 0 ≤ mass k := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    split_ifs
    · exact hw i hi
    · exact le_rfl
  have hgroup (g : ℤ → ℝ) :
      ∑ i ∈ s, w i * g (b i) = ∑ k ∈ bins, mass k * g k := by
    dsimp only [mass]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [ite_mul, bins, Finset.mem_image_of_mem b hi]
  have hleft : (∑ i ∈ s, ∑ j ∈ s, (w i * w j) * K (b i) (b j)) =
      ∑ k ∈ bins, ∑ l ∈ bins, (mass k * mass l) * K k l := by
    calc
      _ = ∑ i ∈ s, w i * ∑ j ∈ s, w j * K (b i) (b j) := by
        simp_rw [Finset.mul_sum, mul_assoc]
      _ = ∑ k ∈ bins, mass k * ∑ j ∈ s, w j * K k (b j) :=
        hgroup (fun k ↦ ∑ j ∈ s, w j * K k (b j))
      _ = _ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hgroup (K k), Finset.mul_sum]
        simp only [mul_assoc]
  have hright : (∑ i ∈ s, ∑ j ∈ s, if b i = b j then w i*w j else 0) =
      ∑ k ∈ bins, mass k ^ 2 := by
    calc
      _ = ∑ i ∈ s, w i * mass (b i) := by simp [mass, Finset.mul_sum, mul_ite, eq_comm]
      _ = _ := by simpa only [sq] using hgroup mass
  have hsym (k l : ℤ) : K k l = K l k := by
    exact congrArg tentBinKernel (by simpa only [neg_sub] using Int.natAbs_neg (l-k))
  have hnonneg (k l : ℤ) : 0 ≤ K k l := by
    dsimp only [K, tentBinKernel]
    split_ifs with h
    · exact zero_le_one
    · have hd : (1:ℝ) < ((k-l).natAbs : ℝ) := by exact_mod_cast Nat.lt_of_not_ge h
      exact mul_nonneg (by norm_num)
        (sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith)))
  have hflip : (∑ k ∈ bins, ∑ l ∈ bins, mass l ^ 2 * K k l) =
      ∑ k ∈ bins, ∑ l ∈ bins, mass k ^ 2 * K k l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hsym l k]
  have hbound : (∑ k ∈ bins, ∑ l ∈ bins, mass k ^ 2 * K k l) ≤
      (13/4 : ℝ) * ∑ k ∈ bins, mass k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← Finset.mul_sum, mul_comm (13/4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (sum_tentBinKernel_le bins k) (pow_nonneg (hmass k) 2)
  have htwice : 2 * (∑ k ∈ bins, ∑ l ∈ bins, (mass k * mass l) * K k l) ≤
      ∑ k ∈ bins, ∑ l ∈ bins, (mass k ^ 2 * K k l + mass l ^ 2 * K k l) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
    have h := mul_nonneg (sq_nonneg (mass k - mass l)) (hnonneg k l)
    linarith only [h]
  simp_rw [Finset.sum_add_distrib] at htwice
  rw [hflip] at htwice
  change (∑ i ∈ s, ∑ j ∈ s, (w i * w j) * K (b i) (b j)) ≤ _
  rw [hleft, hright]
  linarith only [htwice, hbound]

end Andrica
