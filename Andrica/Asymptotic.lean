import Andrica.Defs
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Track C — Unconditional Global & Asymptotic Root-Gap Bounds
-/

namespace Andrica

/-- **T03 (Track C)**: Unconditional Bertrand root-gap bound for all `n`:
`√p_{n+1} - √p_n < (√2 - 1) * √p_n`. -/
theorem andricaDiff_lt_sqrt_two_sub_one_mul (n : ℕ) :
    andricaDiff n < (Real.sqrt 2 - 1) * Real.sqrt (nthPrime n : ℝ) := by
  have h2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hne0 : nthPrime n ≠ 0 := by omega
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (nthPrime n) hne0
  have hnot : ¬ Nat.Prime (2 * nthPrime n) := Nat.not_prime_mul (by decide) (by omega)
  have hlt2 : p < 2 * nthPrime n := lt_of_le_of_ne hle (fun heq => hnot (heq ▸ hp))
  have hsucc_le : nthPrime (n + 1) ≤ p :=
    (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp).mpr hlt
  have hsucc_lt : nthPrime (n + 1) < 2 * nthPrime n := lt_of_le_of_lt hsucc_le hlt2
  have hreal_lt : (nthPrime (n + 1) : ℝ) < 2 * (nthPrime n : ℝ) := by
    exact_mod_cast hsucc_lt
  have hsqrt_lt : Real.sqrt (nthPrime (n + 1) : ℝ) < Real.sqrt 2 * Real.sqrt (nthPrime n : ℝ) := by
    rw [← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg _) hreal_lt
  unfold andricaDiff
  rw [sub_one_mul]
  exact sub_lt_sub_right hsqrt_lt _

/-- **T04 (Track C)**: Unconditional Weak-PNT asymptotic limit:
`(√p_{n+1} - √p_n) / √p_n → 0` as `n → ∞`. -/
theorem tendsto_andricaDiff_div_sqrt_atTop :
    Filter.Tendsto (fun n : ℕ ↦ andricaDiff n / Real.sqrt (nthPrime n : ℝ))
      Filter.atTop (nhds 0) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < (nthPrime n : ℝ) := fun n ↦
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_nthPrime n))
  have hne : ∀ᶠ n : ℕ in Filter.atTop, (nthPrime n : ℝ) ≠ 0 :=
    Filter.Eventually.of_forall fun n ↦ (hpos n).ne'
  have hratio : Filter.Tendsto (fun n : ℕ ↦ (nthPrime (n + 1) : ℝ) / (nthPrime n : ℝ))
      Filter.atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp Nat.isEquivalent_nth_prime_succ
  have hsqrt : Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt ((nthPrime (n + 1) : ℝ) / (nthPrime n : ℝ)) - 1)
      Filter.atTop (nhds (Real.sqrt 1 - 1)) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp hratio).sub_const 1
  rw [Real.sqrt_one, sub_self] at hsqrt
  refine hsqrt.congr fun n ↦ ?_
  have hsqrt_ne : Real.sqrt (nthPrime n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (hpos n)).ne'
  rw [Real.sqrt_div (Nat.cast_nonneg _), andricaDiff, sub_div, div_self hsqrt_ne]

end Andrica
