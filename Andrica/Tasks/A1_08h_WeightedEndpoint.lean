import Mathlib.Analysis.Real.Pi.Bounds
import Andrica.Tasks.A1_08i_UniformEndpoint
import Andrica.Tasks.A1_08e_PerronShells
import Andrica.Tasks.A1_08f_EndpointScales
import Andrica.Tasks.A1_08g_ShortIntervalMoment

namespace Andrica.Tasks.A1_08h

open Finset Filter Andrica Andrica.Tasks.A1_08e Andrica.Tasks.A1_08f Andrica.Tasks.A1_08g

/-- Uniformly in the location and smoothing scale, all divisor-weighted endpoint
charges together cost a fixed logarithmic power times xη + x^α. -/
theorem eventually_divisor_weighted_perron_endpoint (α : ℝ) (hα : 0 < α) (C : ℕ) :
    ∃ L : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, ∀ (η a : ℝ) (S : Finset ℕ),
      0 < η → η ≤ 1 → x / 2 ≤ a → a ≤ 4 * x →
      (∀ n ∈ S, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) →
      ∑ n ∈ S, (n.divisors.card : ℝ) ^ C * perronEndpointCharge η (Real.log (a / n)) ≤
        K * (x * η + x ^ α) * (1 + Real.log x) ^ L := by
  let B := ⌈4 / α⌉₊
  let m := 2 ^ ((2 * B - 1) * C)
  let P := (2 : ℝ) ^ ((B - 1) * C + 1)
  let u := max 1 α
  have hu : 1 ≤ u := le_max_left _ _
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hP : 0 < P := by dsimp [P]; positivity
  obtain ⟨hB, hscales⟩ := eventually_endpoint_scales α hα
  refine ⟨m + 1, 25 * P * u ^ m, by positivity, ?_⟩
  filter_upwards [hscales, eventually_ge_atTop (2 : ℝ)] with x hscale hx
  intro η a S hη hη1 ha ha4 hS
  let r := max (x * η) (x ^ α)
  let D := ⌊r⌋₊
  let V := 1 + Real.log x
  let W := x * η + x ^ α
  have hx0 : 0 < x := by linarith
  have hr : 0 < r := (mul_pos hx0 hη).trans_le (le_max_left _ _)
  have hV : 1 ≤ V := by dsimp [V]; linarith [Real.log_nonneg (by linarith : 1 ≤ x)]
  have hW : 0 < W := by dsimp [W]; positivity
  obtain ⟨hD, hheight, hlog, J, hJcover, hJ⟩ := hscale η hη hη1
  have hharm : (∑ j ∈ Icc 1 (min D (D ^ B)), (j : ℝ)⁻¹) ≤ u * V := by
    calc
      _ ≤ ∑ j ∈ Icc 1 D, (j : ℝ)⁻¹ := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact Icc_subset_Icc_right (min_le_left _ _)
        · intros; positivity
      _ = (harmonic D : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      _ ≤ 1 + Real.log D := harmonic_le_one_add_log D
      _ ≤ u * V := by change Real.log (D : ℝ) ≤ u * Real.log x at hlog; dsimp [V]; linarith
  let A := P * (u * V) ^ m
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hnpos (n : ℕ) (hn : n ∈ S) : 0 < n := by
    exact_mod_cast (hx0.trans_le (hS n hn).1)
  have hsize (n : ℕ) (hn : n ∈ S) : n ≤ D ^ B := by
    exact_mod_cast ((hS n hn).2.trans hheight : (n : ℝ) ≤ (D : ℝ) ^ B)
  have hmass (U : Finset ℕ) (hU : U ⊆ S) (y t : ℝ) (ht : r ≤ t)
      (hI : ∀ n ∈ U, y ≤ (n : ℝ) ∧ (n : ℝ) ≤ y + t) :
      ∑ n ∈ U, (n.divisors.card : ℝ) ^ C ≤ A * t := by
    have hDt : (D : ℝ) ≤ t := (Nat.floor_le hr.le).trans ht
    have hm := short_interval_divisor_moment_le (D := D) (B := B) (C := C)
      (N := D ^ B) hD hB hDt hI (fun n hn =>
        ⟨hnpos n (hU hn), hsize n (hU hn), hsize n (hU hn)⟩)
    calc
      _ ≤ P * t * (∑ j ∈ Icc 1 (min D (D ^ B)), (j : ℝ)⁻¹) ^ m := hm
      _ ≤ P * t * (u * V) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (sum_nonneg fun _ _ => by positivity) hharm _) (mul_nonneg hP.le (hr.le.trans ht))
      _ = A * t := by dsimp only [A]; ring
  have hcover (n : ℕ) (hn : n ∈ S) : |a - (n : ℝ)| ≤ (2 : ℝ)^J * r := by
    apply le_trans _ hJcover
    obtain ⟨hlo, hhi⟩ := hS n hn
    rw [abs_le]
    constructor <;> linarith
  have hs := perronEndpointCharge_sum_le S (fun n => (n.divisors.card : ℝ) ^ C)
    a r (4*x) η A J (by linarith) hr ha4 hη.le hA
    (fun n hn => ⟨hnpos n hn, by linarith [(hS n hn).2]⟩) (fun _ _ => by positivity) hmass hcover
  have hrW : r ≤ W := max_le (le_add_of_nonneg_right (Real.rpow_nonneg hx0.le α)) (by dsimp [W]; linarith [mul_pos hx0 hη])
  have hxη : x*η ≤ W := by dsimp [W]; linarith [Real.rpow_pos_of_pos hx0 α]
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hcoeff : 2 * (4*x) * η / Real.pi ≤ 8 * W := by
    calc
      _ ≤ 2 * (4*x) * η :=
        div_le_self (by positivity) hπ
      _ ≤ _ := by linarith
  have hWmul : W ≤ W * V := by simpa using mul_le_mul_of_nonneg_left hV hW.le
  have hbracket : r + (2*(4*x)*η/Real.pi) * J ≤ 25 * W * V := by
    have hterm := mul_le_mul hcoeff hJ (Nat.cast_nonneg J) (by positivity : 0 ≤ 8*W)
    nlinarith only [hrW, hWmul, hterm]
  calc
    _ ≤ A * (r + (2*(4*x)*η/Real.pi) * J) := hs
    _ ≤ A * (25 * W * V) := mul_le_mul_of_nonneg_left hbracket hA
    _ = _ := by dsimp only [A, V, W]; rw [mul_pow, pow_succ]; ring

/-- The full endpoint estimate for every real scale x ≥ 2 and divisor exponent C ≥ 0. -/
theorem divisor_weighted_perron_endpoint (α C : ℝ) (hα : 0 < α) (hC : 0 ≤ C) :
    ∃ L : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ (x η a : ℝ) (S : Finset ℕ),
      2 ≤ x → 0 < η → η ≤ 1 → x / 2 ≤ a → a ≤ 4 * x →
      (∀ n ∈ S, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) →
      ∑ n ∈ S, (n.divisors.card : ℝ) ^ C * perronEndpointCharge η (Real.log (a / n)) ≤
        K * (x * η + x ^ α) * (1 + Real.log x) ^ L := by
  obtain ⟨L, K, hK, hev⟩ := eventually_divisor_weighted_perron_endpoint α hα ⌈C⌉₊
  exact ⟨L, Andrica.Tasks.A1_08i.uniform_endpoint_of_eventual_ceiling α C hα hC L K hK hev⟩

#print axioms divisor_weighted_perron_endpoint
#print axioms eventually_divisor_weighted_perron_endpoint

end Andrica.Tasks.A1_08h
