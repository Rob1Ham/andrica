import Andrica.Tasks.A1_08a_DivisorMoment
import Andrica.Tasks.A1_08b_SmallDivisor
import Andrica.Tasks.A1_08c_HarmonicDivisorSum
import Andrica.Tasks.A1_08d_IntervalDivisorTransfer
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Andrica.Tasks.A1_08g

open Finset Andrica.Tasks.A1_08a Andrica.Tasks.A1_08b Andrica.Tasks.A1_08c Andrica.Tasks.A1_08d

/-- A divisor moment in a closed real interval, truncated at N and D^B. -/
theorem short_interval_divisor_moment_le {S : Finset ℕ} {D B C N : ℕ} {a h : ℝ}
    (hD : 2 ≤ D) (hB : 1 ≤ B) (hDh : (D : ℝ) ≤ h)
    (hS : ∀ n ∈ S, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ a + h)
    (hsize : ∀ n ∈ S, 1 ≤ n ∧ n ≤ D ^ B ∧ n ≤ N) :
    ∑ n ∈ S, (n.divisors.card : ℝ) ^ C ≤
      (2 : ℝ) ^ ((B - 1) * C + 1) * h *
        (∑ j ∈ Icc 1 (min D N), (j : ℝ)⁻¹) ^ (2 ^ ((2 * B - 1) * C)) := by
  let Q := min D N
  let K := (2 * B - 1) * C
  let L := (2 : ℝ) ^ ((B - 1) * C)
  let Z := ArithmeticFunction.zeta ^ (2 ^ K)
  have hwitness (n : ℕ) (hn : n ∈ S) :
      ∃ d ∈ Icc 1 Q, d ∣ n ∧ (n.divisors.card : ℝ) ^ C ≤ L * (Z d : ℝ) := by
    obtain ⟨hnpos, hnd, hnN⟩ := hsize n hn
    obtain ⟨d, hdvd, hdD, hτ⟩ := exists_small_divisor_card_bound D B n hD hB hnpos hnd
    have hdpos := Nat.pos_of_dvd_of_pos hdvd hnpos
    refine ⟨d, mem_Icc.mpr ⟨hdpos, le_min hdD ((Nat.le_of_dvd hnpos hdvd).trans hnN)⟩, hdvd, ?_⟩
    have hp := Nat.pow_le_pow_left hτ C
    rw [mul_pow, ← pow_mul, ← pow_mul] at hp
    have hz := divisor_moment_le_convolution_pow K d hdpos.ne'
    have hnat := hp.trans (Nat.mul_le_mul_left _ hz)
    dsimp only [L, Z]
    exact_mod_cast hnat
  have hQ : (Q : ℝ) ≤ h := (Nat.cast_le.mpr (min_le_left D N)).trans hDh
  have hh : 0 ≤ h := (Nat.cast_nonneg D).trans hDh
  have hL : 0 ≤ L := by dsimp [L]; positivity
  calc
    _ ≤ 2 * h * ∑ d ∈ Icc 1 Q, (L * (Z d : ℝ)) / d :=
      sum_le_small_divisor_harmonic hQ hS (fun _ _ => by positivity) hwitness
    _ = (2 * h * L) * ∑ d ∈ Icc 1 Q, (Z d : ℝ) / d := by
      simp only [mul_div_assoc, ← Finset.mul_sum, mul_assoc]
    _ ≤ (2 * h * L) * (∑ j ∈ Icc 1 Q, (j : ℝ)⁻¹) ^ (2 ^ K) :=
      mul_le_mul_of_nonneg_left (zeta_pow_reciprocal_sum_le _ _) (by positivity)
    _ = _ := by dsimp only [L, K, Q]; rw [pow_succ (2:ℝ)]; ring

#print axioms short_interval_divisor_moment_le

end Andrica.Tasks.A1_08g
