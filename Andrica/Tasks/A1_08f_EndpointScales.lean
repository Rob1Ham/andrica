import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

open Filter

namespace Andrica.Tasks.A1_08f

/-- A dyadic shell cover with an explicit logarithmic bound on its length. -/
theorem exists_endpoint_dyadic_cutoff (x r : ℝ) (hx : 1 ≤ x) (hr : 1 ≤ r) :
    ∃ J : ℕ, 3 * x ≤ (2 : ℝ) ^ J * r ∧ (J : ℝ) ≤ 3 * (1 + Real.log x) := by
  let j := ⌈2 * Real.log x⌉₊
  have hlog := Real.log_nonneg hx
  have hceil : 2 * Real.log x ≤ (j : ℝ) := Nat.le_ceil _
  have htwo : 1 / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    linarith
  have hxpow : x ≤ (2 : ℝ) ^ j := by
    apply Real.le_pow_of_log_le (by norm_num)
    calc
      Real.log x = (2 * Real.log x) * (1 / 2) := by ring
      _ ≤ (j : ℝ) * Real.log 2 := mul_le_mul hceil htwo (by norm_num) (Nat.cast_nonneg _)
  refine ⟨j + 2, ?_, ?_⟩
  · calc
      3 * x ≤ (2 : ℝ)^j * 4 := by linarith
      _ = (2 : ℝ)^(j + 2) := by rw [pow_add]; norm_num
      _ ≤ (2 : ℝ)^(j + 2) * r := le_mul_of_one_le_right (by positivity) hr
  · have hlt : (j : ℝ) < 2 * Real.log x + 1 := Nat.ceil_lt_add_one (by linarith)
    push_cast
    linarith

/-- Once the half-power exceeds two, the integer floor retains enough scale
for the small-divisor witness at exponent ceil(4/α). -/
theorem endpoint_floor_power_cover (α x r : ℝ) (hα : 0 < α) (hx : 2 ≤ x)
    (hhalf : 2 ≤ x ^ (α / 2)) (hr : x ^ α ≤ r) :
    2 ≤ ⌊r⌋₊ ∧ 2 * x ≤ (⌊r⌋₊ : ℝ) ^ ⌈4 / α⌉₊ := by
  have hx0 : 0 ≤ x := by linarith
  have hsq : (x ^ (α / 2)) ^ (2 : ℕ) = x ^ α := by
    rw [← Real.rpow_mul_natCast hx0]; norm_num
  have hfloor := Nat.lt_floor_add_one r
  have hsmall : x ^ (α / 2) ≤ (⌊r⌋₊ : ℝ) := by
    nlinarith [hsq, sq_nonneg (x ^ (α / 2) - 2)]
  have hD : (2 : ℝ) ≤ (⌊r⌋₊ : ℝ) := hhalf.trans hsmall
  refine ⟨by exact_mod_cast hD, ?_⟩
  have hB : 4 ≤ α * (⌈4 / α⌉₊ : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hα).mp (Nat.le_ceil (4 / α))
  calc
    2 * x ≤ x ^ (2 : ℕ) := by nlinarith
    _ = x ^ (2 : ℝ) := by norm_cast
    _ ≤ x ^ ((α / 2) * (⌈4 / α⌉₊ : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (x ^ (α / 2)) ^ ⌈4 / α⌉₊ := Real.rpow_mul_natCast hx0 _ _
    _ ≤ (⌊r⌋₊ : ℝ) ^ ⌈4 / α⌉₊ := pow_le_pow_left₀ (by positivity) hsmall _

/-- The logarithm of the floor also permits α greater than one. -/
theorem endpoint_floor_log_le (α x η : ℝ) (hx : 1 ≤ x) (hη : η ≤ 1)
    (hD : 0 < ⌊max (x * η) (x ^ α)⌋₊) :
    Real.log (⌊max (x * η) (x ^ α)⌋₊ : ℝ) ≤ max 1 α * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hmax : max (x * η) (x ^ α) ≤ x ^ max 1 α := by
    apply max_le
    · calc
        x * η ≤ x * 1 := mul_le_mul_of_nonneg_left hη hx0.le
        _ = x ^ (1 : ℝ) := by simp
        _ ≤ x ^ max 1 α := Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)
    · exact Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _)
  have hnonneg : 0 ≤ max (x * η) (x ^ α) :=
    (Real.rpow_nonneg hx0.le _).trans (le_max_right _ _)
  calc
    Real.log (⌊max (x * η) (x ^ α)⌋₊ : ℝ) ≤ Real.log (x ^ max 1 α) :=
      Real.log_le_log (by exact_mod_cast hD) ((Nat.floor_le hnonneg).trans hmax)
    _ = max 1 α * Real.log x := Real.log_rpow hx0 _

/-- Uniform real parameters for the floor, dyadic cover, and harmonic factor. -/
theorem eventually_endpoint_scales (α : ℝ) (hα : 0 < α) :
    1 ≤ ⌈4 / α⌉₊ ∧ ∀ᶠ x : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ 1 →
      let r := max (x * η) (x ^ α)
      2 ≤ ⌊r⌋₊ ∧ 2 * x ≤ (⌊r⌋₊ : ℝ) ^ ⌈4 / α⌉₊ ∧
      Real.log (⌊r⌋₊ : ℝ) ≤ max 1 α * Real.log x ∧
      ∃ J : ℕ, 3 * x ≤ (2 : ℝ) ^ J * r ∧ (J : ℝ) ≤ 3 * (1 + Real.log x) := by
  constructor
  · have hp : (0 : ℝ) < (⌈4 / α⌉₊ : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
    exact_mod_cast hp
  · have hg : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ (α / 2) :=
      (tendsto_rpow_atTop (show 0 < α / 2 by positivity)).eventually_ge_atTop 2
    filter_upwards [eventually_ge_atTop (2 : ℝ), hg] with x hx hxhalf
    intro η _ hη
    let r := max (x * η) (x ^ α)
    obtain ⟨hD,hcover⟩ := endpoint_floor_power_cover α x r hα hx hxhalf (le_max_right _ _)
    have hr : 1 ≤ r :=
      (Real.one_le_rpow (by linarith : 1 ≤ x) hα.le).trans (le_max_right _ _)
    exact ⟨hD,hcover,endpoint_floor_log_le α x η (by linarith) hη (show 0 < ⌊r⌋₊ by omega),
      exists_endpoint_dyadic_cutoff x r (by linarith) hr⟩

#print axioms eventually_endpoint_scales

end Andrica.Tasks.A1_08f
