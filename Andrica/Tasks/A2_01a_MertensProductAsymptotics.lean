import Andrica.UnconditionalMertensGateway
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Task `A2_01a` — Unconditional Mertens' First, Second, and Third Theorems

Isolated Neon proof task (`Andrica/Tasks/A2_01a_MertensProductAsymptotics.lean`).
Builds directly on `Andrica.tendsto_sum_vonMangoldt_div_sub_log_neg_eulerMascheroni` (`T91.2`),
`Mathlib.NumberTheory.AbelSummation.sum_mul_eq_sub_integral_mul₁`,
`EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric`, and
`Real.eulerMascheroniConstant_eq_neg_integral_log`.

Establishes:
1. `exists_abs_sum_prime_log_div_sub_log_le` (`A2_01a.1`, Mertens 1st):
   `∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → |∑ p ∈ N.primesBelow, Real.log p / p - Real.log N| ≤ C`.
   *(Proof: Compare with `∑_{k=2}^{N-1} Λ(k)/k - log(N-1) → -γ` from `T91.2`, bounding higher prime
   powers `p^k` (`k ≥ 2`) by `∑_{p ≥ 2} log p / (p * (p - 1)) < ∞`.)*
2. `exists_sum_prime_inv_sdiff_le` (`A2_01a.2`, Mertens 2nd difference bound):
   `∃ C : ℝ, 0 < C ∧ ∀ w z : ℕ, 2 ≤ w → w ≤ z → |∑ p ∈ z.primesBelow \ w.primesBelow, (1 / (p : ℝ)) - Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))| ≤ C / Real.log (w : ℝ)`.
   *(Proof: Abel summation `sum_mul_eq_sub_integral_mul₁` applied to `c(k) = if k.Prime then log k / k else 0`
   and `f(t) = 1 / Real.log t`, using `A2_01a.1`.)*
3. `tendsto_log_mul_prod_one_sub_inv_prime` (`A2_01a.3`, Mertens 3rd):
   `Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) * ∏ p ∈ N.primesBelow, (1 - 1 / (p : ℝ))) Filter.atTop (nhds (Real.exp (-Real.eulerMascheroniConstant)))`.
   *(Proof: 100% real-valued via `s_N = 1 + 1 / log N`: compare `log(∑' n ≥ 1, n^(-s_N)) = log(1/(s_N - 1) + O(1)) = log(log N) + o(1)`
   against `log(∏_{p < N} (1 - 1/p)⁻¹)` using `EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric`
   and `A2_01a.1` + Abel summation to obtain `∫_1^∞ e^{-u}/u du - ∫_0^1 (1 - e^{-u})/u du = ∫_0^∞ log u · e^{-u} du = -γ`
   via `Real.eulerMascheroniConstant_eq_neg_integral_log`!)*

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Finset Filter Topology MeasureTheory

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]; ring
  have h2 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  linarith

private lemma summable_log_div_sq :
    Summable (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ 2) := by
  have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have h1' : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    h1.congr fun n ↦ (Real.rpow_neg (Nat.cast_nonneg n) _).symm
  have hdom : Summable (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    h1'.mul_left 2
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  rcases n with _ | n
  · simp
  · have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hn_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
    have hlog_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg hn_ge1
    rw [Real.norm_of_nonneg (div_nonneg hlog_nn (sq_nonneg _))]
    have hlog_le := log_le_two_sqrt hn_pos
    have hrpow : Real.sqrt ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 =
        ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) 2,
        ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
      norm_num
    calc Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2
        ≤ (2 * Real.sqrt ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ 2 := by gcongr
      _ = 2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
      _ = 2 * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hrpow]

private lemma sum_vonMangoldt_nonprime_le (N : ℕ) :
    ∑ k ∈ (Finset.Icc 2 N).filter (fun k ↦ ¬ k.Prime),
        ArithmeticFunction.vonMangoldt k / (k : ℝ) ≤
      ∑' n : ℕ, (4 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have h1' : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    h1.congr fun n ↦ (Real.rpow_neg (Nat.cast_nonneg n) _).symm
  have hsum_rpow : Summable (fun n : ℕ ↦ (4 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    h1'.mul_left 4
  set Spp := (Finset.Icc 2 N).filter (fun k ↦ ¬ k.Prime ∧ IsPrimePow k)
  have hSpp_eq :
      ∑ k ∈ (Finset.Icc 2 N).filter (fun k ↦ ¬ k.Prime),
          ArithmeticFunction.vonMangoldt k / (k : ℝ) =
        ∑ k ∈ Spp, ArithmeticFunction.vonMangoldt k / (k : ℝ) := by
    have hsub : Spp ⊆ (Finset.Icc 2 N).filter (fun k ↦ ¬ k.Prime) := by
      intro k hk
      simp only [Spp, Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.1⟩
    rw [← Finset.sum_subset hsub]
    intro k hk hnot
    simp only [Finset.mem_filter, Spp, not_and] at hk hnot
    have hnp : ¬ IsPrimePow k := hnot hk.1 hk.2
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp, zero_div]
  rw [hSpp_eq]
  set T := (N + 1).primesBelow ×ˢ Finset.Icc 2 (N + 1)
  have hmap_le :
      ∑ k ∈ Spp, ArithmeticFunction.vonMangoldt k / (k : ℝ) ≤
        ∑ pm ∈ T, Real.log (pm.1 : ℝ) / (pm.1 : ℝ) ^ pm.2 := by
    refine Finset.sum_le_sum_of_injOn
      (fun k ↦ (k.minFac, k.factorization k.minFac)) ?_ ?_ ?_ ?_
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Spp, Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
      obtain ⟨q₁, r₁, hq₁, hr₁, hqr₁⟩ := (isPrimePow_nat_iff k₁).mp hk₁.2.2
      obtain ⟨q₂, r₂, hq₂, hr₂, hqr₂⟩ := (isPrimePow_nat_iff k₂).mp hk₂.2.2
      have hmin₁ : k₁.minFac = q₁ := by rw [← hqr₁, Nat.pow_minFac hr₁.ne', hq₁.minFac_eq]
      have hmin₂ : k₂.minFac = q₂ := by rw [← hqr₂, Nat.pow_minFac hr₂.ne', hq₂.minFac_eq]
      have hfac₁ : k₁.factorization k₁.minFac = r₁ := by
        rw [hmin₁, ← hqr₁]; exact Nat.factorization_pow_self hq₁
      have hfac₂ : k₂.factorization k₂.minFac = r₂ := by
        rw [hmin₂, ← hqr₂]; exact Nat.factorization_pow_self hq₂
      have hq_eq : q₁ = q₂ := by
        have h1 : k₁.minFac = k₂.minFac := congr_arg Prod.fst heq
        rwa [hmin₁, hmin₂] at h1
      have hr_eq : r₁ = r₂ := by
        have h2 : k₁.factorization k₁.minFac = k₂.factorization k₂.minFac := congr_arg Prod.snd heq
        rwa [hfac₁, hfac₂] at h2
      rw [← hqr₁, ← hqr₂, hq_eq, hr_eq]
    · rw [Finset.image_subset_iff]
      intro k hk
      simp only [Spp, Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk2, hkN⟩, hnk, hpp⟩ := hk
      obtain ⟨q, r, hq, hr, hqr⟩ := (isPrimePow_nat_iff k).mp hpp
      have hmin : k.minFac = q := by
        rw [← hqr, Nat.pow_minFac hr.ne', hq.minFac_eq]
      have hfac : k.factorization k.minFac = r := by
        rw [hmin, ← hqr]; exact Nat.factorization_pow_self hq
      have hr2 : 2 ≤ r := by
        by_contra hlt
        have hr1 : r = 1 := by omega
        rw [hr1, pow_one] at hqr
        exact hnk (hqr ▸ hq)
      have hq_le_k : q ≤ k := by
        rw [← hqr]
        exact Nat.le_self_pow hr.ne' q
      have hr_lt_pow : r < 2 ^ r := Nat.lt_two_pow_self
      have h2pow_le : 2 ^ r ≤ q ^ r := Nat.pow_le_pow_left hq.two_le r
      simp only [T, Finset.mem_product, Nat.mem_primesBelow, Finset.mem_Icc]
      refine ⟨⟨by omega, hmin ▸ hq⟩, ⟨hfac ▸ hr2, by omega⟩⟩
    · intro k hk
      simp only [Spp, Finset.mem_filter] at hk
      obtain ⟨q, r, hq, hr, hqr⟩ := (isPrimePow_nat_iff k).mp hk.2.2
      have hmin : k.minFac = q := by rw [← hqr, Nat.pow_minFac hr.ne', hq.minFac_eq]
      have hfac : k.factorization k.minFac = r := by
        rw [hmin, ← hqr]; exact Nat.factorization_pow_self hq
      have hfac' : k.factorization q = r := by rw [← hmin]; exact hfac
      change ArithmeticFunction.vonMangoldt k / (k : ℝ) ≤
        Real.log (k.minFac : ℝ) / (k.minFac : ℝ) ^ (k.factorization k.minFac)
      rw [hmin, hfac', ← hqr, ArithmeticFunction.vonMangoldt_apply_pow hr.ne',
        ArithmeticFunction.vonMangoldt_apply_prime hq, Nat.cast_pow]
    · intro pm hpm _
      simp only [T, Finset.mem_product, Nat.mem_primesBelow, Finset.mem_Icc] at hpm
      have h1 : (1 : ℝ) ≤ (pm.1 : ℝ) := by exact_mod_cast hpm.1.2.one_lt.le
      exact div_nonneg (Real.log_nonneg h1) (by positivity)
  have hT_eq :
      ∑ pm ∈ T, Real.log (pm.1 : ℝ) / (pm.1 : ℝ) ^ pm.2 =
        ∑ p ∈ (N + 1).primesBelow,
          Real.log (p : ℝ) * ∑ m ∈ Finset.Icc 2 (N + 1), ((p : ℝ)⁻¹) ^ m := by
    dsimp [T]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inv_pow, div_eq_mul_inv]
  have hgeom_le : ∀ p ∈ (N + 1).primesBelow,
      Real.log (p : ℝ) * ∑ m ∈ Finset.Icc 2 (N + 1), ((p : ℝ)⁻¹) ^ m ≤
        (4 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primesBelow.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hr_nn : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    have hr_le : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_iff_one_le_mul₀ hp_pos]; linarith
    have hr_lt : (p : ℝ)⁻¹ < 1 := by linarith
    have hsum_m : ∑ m ∈ Finset.Icc 2 (N + 1), ((p : ℝ)⁻¹) ^ m =
        ((p : ℝ)⁻¹) ^ 2 * ∑ j ∈ Finset.range N, ((p : ℝ)⁻¹) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ ↦ m - 2)
        (fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega))
        (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
        (fun j hj ↦ ⟨j + 2, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega), by omega⟩)
        (fun m hm ↦ ?_)
      rw [Finset.mem_Icc] at hm
      rw [← pow_add, Nat.add_sub_cancel' hm.1]
    have hgeom : ∑ j ∈ Finset.range N, ((p : ℝ)⁻¹) ^ j ≤ (1 - (p : ℝ)⁻¹)⁻¹ :=
      ((hasSum_geometric_of_lt_one hr_nn hr_lt).summable.sum_le_tsum (Finset.range N)
        fun j _ ↦ by positivity).trans_eq (tsum_geometric_of_lt_one hr_nn hr_lt)
    have hprod_eq : ((p : ℝ)⁻¹) ^ 2 * (1 - (p : ℝ)⁻¹)⁻¹ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp [hp_pos.ne', show (p : ℝ) - 1 ≠ 0 by linarith]
    have hgeom_bound :
        Real.log (p : ℝ) * ∑ m ∈ Finset.Icc 2 (N + 1), ((p : ℝ)⁻¹) ^ m ≤
          Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [hsum_m]
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      calc Real.log (p : ℝ) * (((p : ℝ)⁻¹) ^ 2 * ∑ j ∈ Finset.range N, ((p : ℝ)⁻¹) ^ j)
          ≤ Real.log (p : ℝ) * (((p : ℝ)⁻¹) ^ 2 * (1 - (p : ℝ)⁻¹)⁻¹) := by gcongr
        _ = Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by rw [hprod_eq, mul_one_div]
    have hlog_le := log_le_two_sqrt hp_pos
    have hp_sub : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
    have hrpow : Real.sqrt (p : ℝ) / (p : ℝ) ^ 2 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_natCast (p : ℝ) 2,
        ← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos]
      norm_num
    calc Real.log (p : ℝ) * ∑ m ∈ Finset.Icc 2 (N + 1), ((p : ℝ)⁻¹) ^ m
        ≤ Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := hgeom_bound
      _ ≤ (2 * Real.sqrt (p : ℝ)) / ((p : ℝ) * ((p : ℝ) / 2)) := by gcongr
      _ = 4 * (Real.sqrt (p : ℝ) / (p : ℝ) ^ 2) := by ring
      _ = 4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hrpow]
  calc ∑ k ∈ Spp, ArithmeticFunction.vonMangoldt k / (k : ℝ)
      ≤ ∑ pm ∈ T, Real.log (pm.1 : ℝ) / (pm.1 : ℝ) ^ pm.2 := hmap_le
    _ = ∑ p ∈ (N + 1).primesBelow,
          Real.log (p : ℝ) * ∑ m ∈ Finset.Icc 2 (N + 1), ((p : ℝ)⁻¹) ^ m := hT_eq
    _ ≤ ∑ p ∈ (N + 1).primesBelow, (4 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Finset.sum_le_sum hgeom_le
    _ ≤ ∑' n : ℕ, (4 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
        hsum_rpow.sum_le_tsum _ (fun n _ ↦ by positivity)

/-- **A2_01a.1 (Mertens' First Theorem for Primes)**:
`∑_{p < N} log p / p = log N + O(1)` uniformly for all `N ≥ 2`. -/
theorem exists_abs_sum_prime_log_div_sub_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |(∑ p ∈ N.primesBelow, Real.log (p : ℝ) / (p : ℝ)) - Real.log (N : ℝ)| ≤ C := by
  have hmert := Metric.tendsto_atTop.mp tendsto_sum_vonMangoldt_div_sub_log_neg_eulerMascheroni
    1 one_pos
  obtain ⟨N₀, hN₀⟩ := hmert
  set C_pp : ℝ := ∑' n : ℕ, (4 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))
  have hC_pp_nn : 0 ≤ C_pp := tsum_nonneg fun n ↦ by positivity
  set C_fin : ℝ := ∑ M ∈ Finset.Ico 2 N₀,
    |(∑ p ∈ M.primesBelow, Real.log (p : ℝ) / (p : ℝ)) - Real.log (M : ℝ)|
  have hC_fin_nn : 0 ≤ C_fin := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set C : ℝ := max 1 (|Real.eulerMascheroniConstant| + 2 + C_pp + C_fin)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun N hN ↦ ?_⟩
  by_cases hN_lt : N < N₀
  · have hmem : N ∈ Finset.Ico 2 N₀ := Finset.mem_Ico.mpr ⟨hN, hN_lt⟩
    have hle : |(∑ p ∈ N.primesBelow, Real.log (p : ℝ) / (p : ℝ)) - Real.log (N : ℝ)| ≤ C_fin :=
      Finset.single_le_sum
        (f := fun M : ℕ ↦ |(∑ p ∈ M.primesBelow, Real.log (p : ℝ) / (p : ℝ)) - Real.log (M : ℝ)|)
        (fun _ _ ↦ abs_nonneg _) hmem
    have hle' : C_fin ≤ C :=
      (le_add_of_nonneg_left (by positivity : 0 ≤ |Real.eulerMascheroniConstant| + 2 + C_pp)).trans
        (le_max_right _ _)
    exact hle.trans hle'
  · have hN_ge : N₀ ≤ N := not_lt.mp hN_lt
    have hm1 := hN₀ N hN_ge
    rw [Real.dist_eq] at hm1
    have hlog_vM :
        |(∑ k ∈ Finset.Icc 2 N, ArithmeticFunction.vonMangoldt k / (k : ℝ)) - Real.log (N : ℝ)| ≤
          |Real.eulerMascheroniConstant| + 1 := by
      have := abs_sub_abs_le_abs_sub
        ((∑ k ∈ Finset.Icc 2 N, ArithmeticFunction.vonMangoldt k / (k : ℝ)) - Real.log (N : ℝ))
        (-Real.eulerMascheroniConstant)
      rw [abs_neg] at this
      linarith
    have hsplit_prime :
        ∑ k ∈ (Finset.Icc 2 N).filter Nat.Prime, ArithmeticFunction.vonMangoldt k / (k : ℝ) =
          (∑ p ∈ N.primesBelow, Real.log (p : ℝ) / (p : ℝ)) +
            (if N.Prime then Real.log (N : ℝ) / (N : ℝ) else 0) := by
      have hset : (Finset.Icc 2 N).filter Nat.Prime =
          if N.Prime then insert N N.primesBelow else N.primesBelow := by
        ext k
        split_ifs with hNp
        · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Nat.mem_primesBelow]
          constructor
          · rintro ⟨⟨_, hkN⟩, hkp⟩
            rcases eq_or_lt_of_le hkN with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hlt, hkp⟩
          · rintro (rfl | ⟨hlt, hkp⟩)
            · exact ⟨⟨hN, le_rfl⟩, hNp⟩
            · exact ⟨⟨hkp.two_le, hlt.le⟩, hkp⟩
        · simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesBelow]
          constructor
          · rintro ⟨⟨_, hkN⟩, hkp⟩
            refine ⟨lt_of_le_of_ne hkN ?_, hkp⟩
            rintro rfl; exact hNp hkp
          · rintro ⟨hlt, hkp⟩
            exact ⟨⟨hkp.two_le, hlt.le⟩, hkp⟩
      rw [hset]
      split_ifs with hNp
      · have hN_not : N ∉ N.primesBelow := fun h ↦ (Nat.mem_primesBelow.mp h).1.false
        rw [Finset.sum_insert hN_not, ArithmeticFunction.vonMangoldt_apply_prime hNp, add_comm]
        refine congrArg (· + _) (Finset.sum_congr rfl fun p hp ↦ ?_)
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.mem_primesBelow.mp hp).2]
      · rw [add_zero]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.mem_primesBelow.mp hp).2]
    have hsplit_Icc :
        (∑ k ∈ Finset.Icc 2 N, ArithmeticFunction.vonMangoldt k / (k : ℝ)) =
          (∑ k ∈ (Finset.Icc 2 N).filter Nat.Prime, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ k ∈ (Finset.Icc 2 N).filter (fun k ↦ ¬ k.Prime),
              ArithmeticFunction.vonMangoldt k / (k : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 N) Nat.Prime
        (fun k ↦ ArithmeticFunction.vonMangoldt k / (k : ℝ))).symm
    have hN_term : 0 ≤ (if N.Prime then Real.log (N : ℝ) / (N : ℝ) else 0) ∧
        (if N.Prime then Real.log (N : ℝ) / (N : ℝ) else 0) ≤ 1 := by
      split_ifs
      · have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        refine ⟨div_nonneg (Real.log_nonneg hN_ge1) hN_pos.le, ?_⟩
        rw [div_le_one hN_pos]
        linarith [Real.log_le_sub_one_of_pos hN_pos]
      · norm_num
    have hpp_nn : 0 ≤ ∑ k ∈ (Finset.Icc 2 N).filter (fun k ↦ ¬ k.Prime),
        ArithmeticFunction.vonMangoldt k / (k : ℝ) :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    have hpp_le := sum_vonMangoldt_nonprime_le N
    have hdiff_le :
        |(∑ p ∈ N.primesBelow, Real.log (p : ℝ) / (p : ℝ)) -
            (∑ k ∈ Finset.Icc 2 N, ArithmeticFunction.vonMangoldt k / (k : ℝ))| ≤
          1 + C_pp := by
      rw [hsplit_Icc, hsplit_prime, abs_sub_comm]
      have h_eq :
          (∑ p ∈ N.primesBelow, Real.log (p : ℝ) / (p : ℝ)) +
              (if N.Prime then Real.log (N : ℝ) / (N : ℝ) else 0) +
              (∑ k ∈ (Finset.Icc 2 N).filter (fun k ↦ ¬ k.Prime),
                ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
              (∑ p ∈ N.primesBelow, Real.log (p : ℝ) / (p : ℝ)) =
            (if N.Prime then Real.log (N : ℝ) / (N : ℝ) else 0) +
              (∑ k ∈ (Finset.Icc 2 N).filter (fun k ↦ ¬ k.Prime),
                ArithmeticFunction.vonMangoldt k / (k : ℝ)) := by ring
      rw [h_eq, abs_of_nonneg (add_nonneg hN_term.1 hpp_nn)]
      linarith
    have htri := abs_add_le
      ((∑ p ∈ N.primesBelow, Real.log (p : ℝ) / (p : ℝ)) -
        (∑ k ∈ Finset.Icc 2 N, ArithmeticFunction.vonMangoldt k / (k : ℝ)))
      ((∑ k ∈ Finset.Icc 2 N, ArithmeticFunction.vonMangoldt k / (k : ℝ)) - Real.log (N : ℝ))
    have h_sum_eq :
        (∑ p ∈ N.primesBelow, Real.log (p : ℝ) / (p : ℝ)) - Real.log (N : ℝ) =
          ((∑ p ∈ N.primesBelow, Real.log (p : ℝ) / (p : ℝ)) -
            (∑ k ∈ Finset.Icc 2 N, ArithmeticFunction.vonMangoldt k / (k : ℝ))) +
          ((∑ k ∈ Finset.Icc 2 N, ArithmeticFunction.vonMangoldt k / (k : ℝ)) - Real.log (N : ℝ)) := by
      ring
    rw [h_sum_eq]
    calc |(∑ p ∈ N.primesBelow, Real.log (p : ℝ) / (p : ℝ)) -
            (∑ k ∈ Finset.Icc 2 N, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          ((∑ k ∈ Finset.Icc 2 N, ArithmeticFunction.vonMangoldt k / (k : ℝ)) - Real.log (N : ℝ))|
        ≤ |(∑ p ∈ N.primesBelow, Real.log (p : ℝ) / (p : ℝ)) -
              (∑ k ∈ Finset.Icc 2 N, ArithmeticFunction.vonMangoldt k / (k : ℝ))| +
            |(∑ k ∈ Finset.Icc 2 N, ArithmeticFunction.vonMangoldt k / (k : ℝ)) - Real.log (N : ℝ)| := htri
      _ ≤ (1 + C_pp) + (|Real.eulerMascheroniConstant| + 1) := add_le_add hdiff_le hlog_vM
      _ ≤ |Real.eulerMascheroniConstant| + 2 + C_pp + C_fin := by linarith
      _ ≤ C := le_max_right _ _

/-! ### Internal Abel-Summation Helpers for `A2_01a.2` and `A2_01a.3` -/

private noncomputable def primeLogDivCoeff (k : ℕ) : ℝ :=
  if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0

private lemma sum_Icc_primeLogDivCoeff (M : ℕ) :
    (∑ k ∈ Finset.Icc 0 M, primeLogDivCoeff k) =
      ∑ p ∈ (M + 1).primesBelow, Real.log (p : ℝ) / (p : ℝ) := by
  have hsub : (Finset.Icc 0 M).filter Nat.Prime = (M + 1).primesBelow := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨_, hpM⟩, hp⟩; exact ⟨by omega, hp⟩
    · rintro ⟨hpM, hp⟩; exact ⟨⟨Nat.zero_le p, by omega⟩, hp⟩
  rw [← hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ rfl

private lemma exists_abs_sum_Icc_primeLogDivCoeff_sub_log_le :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, 2 ≤ t →
      |(∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLogDivCoeff k) - Real.log t| ≤ C₁ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_sum_prime_log_div_sub_log_le
  refine ⟨C + 1, by linarith, fun t ht ↦ ?_⟩
  have hfloor2 : 2 ≤ ⌊t⌋₊ := Nat.le_floor ht
  have hfloor_pos : (0 : ℝ) < (⌊t⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊t⌋₊)
  rw [sum_Icc_primeLogDivCoeff ⌊t⌋₊]
  have h1 := hC (⌊t⌋₊ + 1) (by omega)
  have hlog_sub : 0 ≤ Real.log ((⌊t⌋₊ + 1 : ℕ) : ℝ) - Real.log t := by
    have ht_lt : t ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact (Nat.lt_floor_add_one t).le
    exact sub_nonneg.mpr (Real.log_le_log (by linarith) ht_lt)
  have hlog_le : Real.log ((⌊t⌋₊ + 1 : ℕ) : ℝ) - Real.log t ≤ 1 := by
    have hfloor_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
    have hle1 : Real.log ((⌊t⌋₊ + 1 : ℕ) : ℝ) - Real.log t ≤
        Real.log ((⌊t⌋₊ + 1 : ℕ) : ℝ) - Real.log (⌊t⌋₊ : ℝ) :=
      sub_le_sub_left (Real.log_le_log hfloor_pos hfloor_le) _
    have hdiv : Real.log ((⌊t⌋₊ + 1 : ℕ) : ℝ) - Real.log (⌊t⌋₊ : ℝ) =
        Real.log (1 + 1 / (⌊t⌋₊ : ℝ)) := by
      rw [← Real.log_div (by positivity) hfloor_pos.ne']
      congr 1; push_cast; field_simp [hfloor_pos.ne']
    have hlog_one : Real.log (1 + 1 / (⌊t⌋₊ : ℝ)) ≤ 1 / (⌊t⌋₊ : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (⌊t⌋₊ : ℝ))]
    have hinv_le : 1 / (⌊t⌋₊ : ℝ) ≤ 1 := by
      rw [div_le_one hfloor_pos]; exact_mod_cast (by omega : 1 ≤ ⌊t⌋₊)
    linarith
  have h_eq :
      (∑ p ∈ (⌊t⌋₊ + 1).primesBelow, Real.log (p : ℝ) / (p : ℝ)) - Real.log t =
        ((∑ p ∈ (⌊t⌋₊ + 1).primesBelow, Real.log (p : ℝ) / (p : ℝ)) -
          Real.log ((⌊t⌋₊ + 1 : ℕ) : ℝ)) +
          (Real.log ((⌊t⌋₊ + 1 : ℕ) : ℝ) - Real.log t) := by ring
  rw [h_eq]
  have := abs_add_le
    ((∑ p ∈ (⌊t⌋₊ + 1).primesBelow, Real.log (p : ℝ) / (p : ℝ)) -
      Real.log ((⌊t⌋₊ + 1 : ℕ) : ℝ))
    (Real.log ((⌊t⌋₊ + 1 : ℕ) : ℝ) - Real.log t)
  rw [abs_of_nonneg hlog_sub] at this
  linarith

/-- **A2_01a.2 (Mertens' Second Theorem — Effective Difference Bound)**:
For all `2 ≤ w ≤ z`, `∑_{w ≤ p < z} 1/p = log(log z / log w) + O(1 / log w)`. -/
theorem exists_abs_sum_prime_inv_sdiff_sub_log_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      |(∑ p ∈ z.primesBelow \ w.primesBelow, (1 / (p : ℝ))) -
          Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))| ≤ C / Real.log (w : ℝ) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_sum_Icc_primeLogDivCoeff_sub_log_le
  refine ⟨3 * C₁ + 1, by linarith, fun w z hw hwz ↦ ?_⟩
  have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hw2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hlogw_pos : 0 < Real.log (w : ℝ) := Real.log_pos (by linarith)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlogw_le_logz : Real.log (w : ℝ) ≤ Real.log (z : ℝ) :=
    Real.log_le_log hw_pos (by exact_mod_cast hwz)
  let f : ℝ → ℝ := fun t ↦ (Real.log t)⁻¹
  let f' : ℝ → ℝ := fun t ↦ -1 / (t * (Real.log t) ^ 2)
  let S : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLogDivCoeff k
  let E : ℝ → ℝ := fun t ↦ S t - Real.log t
  have hf_hasDeriv : ∀ t ∈ Set.Icc (w : ℝ) z, HasDerivAt f (f' t) t := by
    intro t ht
    have ht2 : 2 ≤ t := hw2.trans ht.1
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have ht_ne : t ≠ 0 := by linarith
    have h := (Real.hasDerivAt_log ht_ne).inv hlogt_pos.ne'
    refine h.congr_deriv ?_
    dsimp [f']
    ring
  have hf'_cont : ContinuousOn f' (Set.Icc (w : ℝ) z) := by
    refine ContinuousOn.div continuousOn_const ?_ fun t ht ↦ ?_
    · exact continuousOn_id.mul
        ((Real.continuousOn_log.mono fun t ht ↦ (by linarith [hw2.trans ht.1] : t ≠ 0)).pow 2)
    · have ht2 : 2 ≤ t := hw2.trans ht.1
      exact mul_ne_zero (by linarith) (pow_ne_zero 2 (Real.log_pos (by linarith)).ne')
  have hf_deriv_eq : ∀ t ∈ Set.Icc (w : ℝ) z, deriv f t = f' t :=
    fun t ht ↦ (hf_hasDeriv t ht).deriv
  have h_abel := sum_mul_eq_sub_sub_integral_mul' primeLogDivCoeff hwz
    (fun t ht ↦ (hf_hasDeriv t ht).differentiableAt)
    (hf'_cont.congr (fun t ht ↦ hf_deriv_eq t ht) |>.integrableOn_Icc)
  have h_end_diff :
      |(∑ p ∈ z.primesBelow \ w.primesBelow, (1 / (p : ℝ))) -
          (∑ k ∈ Finset.Ioc w z, f (k : ℝ) * primeLogDivCoeff k)| ≤ 1 / Real.log (w : ℝ) := by
    have hsum_sdiff :
        ∑ p ∈ z.primesBelow \ w.primesBelow, (1 / (p : ℝ)) =
          ∑ k ∈ Finset.Ico w z, f (k : ℝ) * primeLogDivCoeff k := by
      have hset : z.primesBelow \ w.primesBelow = (Finset.Ico w z).filter Nat.Prime := by
        ext p
        simp only [Finset.mem_sdiff, Nat.mem_primesBelow, Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hpz, hp⟩, hnp⟩
          refine ⟨⟨?_, hpz⟩, hp⟩
          by_contra hlt; exact hnp ⟨not_le.mp hlt, hp⟩
        · rintro ⟨⟨hwp, hpz⟩, hp⟩
          exact ⟨⟨hpz, hp⟩, fun h ↦ absurd h.1 (not_lt.mpr hwp)⟩
      rw [hset, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : 2 ≤ k := hw.trans (Finset.mem_Ico.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hlogk_ne : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
      dsimp [f, primeLogDivCoeff]
      split_ifs
      · field_simp [hlogk_ne]
      · simp
    have hsum_Icc_w :
        (∑ k ∈ Finset.Ico w z, f (k : ℝ) * primeLogDivCoeff k) +
            f (z : ℝ) * primeLogDivCoeff z =
          (∑ k ∈ Finset.Ioc w z, f (k : ℝ) * primeLogDivCoeff k) +
            f (w : ℝ) * primeLogDivCoeff w := by
      let g : ℕ → ℝ := fun k ↦ f (k : ℝ) * primeLogDivCoeff k
      change (∑ k ∈ Finset.Ico w z, g k) + g z = (∑ k ∈ Finset.Ioc w z, g k) + g w
      have hIco : insert z (Finset.Ico w z) = Finset.Icc w z := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Icc]; omega
      have hIoc : insert w (Finset.Ioc w z) = Finset.Icc w z := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Ioc, Finset.mem_Icc]; omega
      have hz_not : z ∉ Finset.Ico w z := by simp
      have hw_not : w ∉ Finset.Ioc w z := by simp
      rw [add_comm _ (g z), ← Finset.sum_insert hz_not, hIco,
        add_comm _ (g w), ← Finset.sum_insert hw_not, hIoc]
    have hterm_bound : ∀ k : ℕ, 2 ≤ k →
        0 ≤ f (k : ℝ) * primeLogDivCoeff k ∧ f (k : ℝ) * primeLogDivCoeff k ≤ 1 / (k : ℝ) := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hlogk_ne : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
      dsimp [f, primeLogDivCoeff]
      split_ifs
      · have heq : (Real.log (k : ℝ))⁻¹ * (Real.log (k : ℝ) / (k : ℝ)) = 1 / (k : ℝ) := by
          field_simp [hlogk_ne]
        rw [heq]
        exact ⟨by positivity, le_rfl⟩
      · rw [mul_zero]
        exact ⟨le_rfl, by positivity⟩
    have hw_bnd := hterm_bound w hw
    have hz_bnd := hterm_bound z (hw.trans hwz)
    have hdiff_eq :
        (∑ p ∈ z.primesBelow \ w.primesBelow, (1 / (p : ℝ))) -
            (∑ k ∈ Finset.Ioc w z, f (k : ℝ) * primeLogDivCoeff k) =
          f (w : ℝ) * primeLogDivCoeff w - f (z : ℝ) * primeLogDivCoeff z := by
      rw [hsum_sdiff]; linarith
    rw [hdiff_eq]
    have hinv_z_le : 1 / (z : ℝ) ≤ 1 / (w : ℝ) :=
      one_div_le_one_div_of_le hw_pos (by exact_mod_cast hwz)
    have hlogw_le_w : Real.log (w : ℝ) ≤ (w : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hw_pos]
    have hw_inv_le : 1 / (w : ℝ) ≤ 1 / Real.log (w : ℝ) :=
      one_div_le_one_div_of_le hlogw_pos hlogw_le_w
    rw [abs_le]
    constructor <;> linarith
  -- Now evaluate the Abel integral main term and error term
  have hwz_real : (w : ℝ) ≤ (z : ℝ) := by exact_mod_cast hwz
  have hS_int : IntervalIntegrable (fun t ↦ deriv f t * S t) volume (w : ℝ) z := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hwz_real]
    exact integrableOn_mul_sum_Icc primeLogDivCoeff hw_pos.le
      ((hf'_cont.congr fun t ht ↦ hf_deriv_eq t ht).integrableOn_Icc)
  have hlog_int : IntervalIntegrable (fun t ↦ deriv f t * Real.log t) volume (w : ℝ) z := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hwz_real]
    have hcont : ContinuousOn (fun t ↦ f' t * Real.log t) (Set.Icc (w : ℝ) z) :=
      hf'_cont.mul (Real.continuousOn_log.mono fun t ht ↦ (by linarith [hw2.trans ht.1] : t ≠ 0))
    exact (hcont.congr fun t ht ↦ by rw [hf_deriv_eq t ht]).integrableOn_Icc
  have hE_int : IntervalIntegrable (fun t ↦ deriv f t * E t) volume (w : ℝ) z := by
    have hfun : (fun t ↦ deriv f t * E t) = (fun t ↦ deriv f t * S t - deriv f t * Real.log t) := by
      ext t; dsimp [E]; ring
    rw [hfun]
    exact hS_int.sub hlog_int
  have hmain_int :
      ∫ t in (w : ℝ)..z, deriv f t * Real.log t =
        -Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)) := by
    have h_ftc : ∀ t ∈ Set.uIcc (w : ℝ) z,
        HasDerivAt (fun x ↦ -Real.log (Real.log x)) (deriv f t * Real.log t) t := by
      intro t ht
      rw [Set.uIcc_of_le hwz_real] at ht
      have ht2 : 2 ≤ t := hw2.trans ht.1
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
      have hlog_log := (Real.hasDerivAt_log hlogt_pos.ne').comp t (Real.hasDerivAt_log (by linarith))
      refine hlog_log.neg.congr_deriv ?_
      rw [hf_deriv_eq t ht]
      dsimp [f']
      field_simp [hlogt_pos.ne', show t ≠ 0 by linarith]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_ftc hlog_int,
      Real.log_div hlogz_pos.ne' hlogw_pos.ne']
    ring
  have hE_int_bound :
      |∫ t in (w : ℝ)..z, deriv f t * E t| ≤ C₁ * (1 / Real.log (w : ℝ) - 1 / Real.log (z : ℝ)) := by
    have h_abs := intervalIntegral.abs_integral_le_integral_abs (a := (w : ℝ)) (b := z)
      (μ := volume) (f := fun t ↦ deriv f t * E t) hwz_real
    have h_g_int : IntervalIntegrable (fun t ↦ C₁ * (-f' t)) volume (w : ℝ) z :=
      (hf'_cont.neg.const_mul C₁).intervalIntegrable_of_Icc hwz_real
    have h_mono :
        ∫ t in (w : ℝ)..z, |deriv f t * E t| ≤ ∫ t in (w : ℝ)..z, C₁ * (-f' t) := by
      refine intervalIntegral.integral_mono_on hwz_real hE_int.abs h_g_int fun t ht ↦ ?_
      have ht2 : 2 ≤ t := hw2.trans ht.1
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
      have hf'_nonpos : f' t ≤ 0 := by
        dsimp [f']
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg (by linarith) (sq_nonneg _))
      rw [hf_deriv_eq t ht, abs_mul, abs_of_nonpos hf'_nonpos]
      exact mul_le_mul_of_nonneg_left (hC₁ t ht2) (neg_nonneg.mpr hf'_nonpos) |>.trans_eq (mul_comm _ _)
    have h_ftc : ∫ t in (w : ℝ)..z, C₁ * (-f' t) = C₁ * (1 / Real.log (w : ℝ) - 1 / Real.log (z : ℝ)) := by
      have hd : ∀ t ∈ Set.uIcc (w : ℝ) z,
          HasDerivAt (fun x ↦ -(C₁ * (Real.log x)⁻¹)) (C₁ * (-f' t)) t := by
        intro t ht
        rw [Set.uIcc_of_le hwz_real] at ht
        have ht2 : 2 ≤ t := hw2.trans ht.1
        have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
        have h := ((Real.hasDerivAt_log (by linarith)).inv hlogt_pos.ne').const_mul C₁
        refine h.neg.congr_deriv ?_
        dsimp [f']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd h_g_int]
      simp only [one_div]; ring
    exact h_abs.trans (h_mono.trans_eq h_ftc)
  have hS_split_int :
      ∫ t in Set.Ioc (w : ℝ) z, deriv f t * S t =
        (∫ t in (w : ℝ)..z, deriv f t * Real.log t) + ∫ t in (w : ℝ)..z, deriv f t * E t := by
    rw [← intervalIntegral.integral_of_le hwz_real, ← intervalIntegral.integral_add hlog_int hE_int]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [E]; ring
  have hfz_log : f (z : ℝ) * Real.log (z : ℝ) = 1 := by
    dsimp [f]; field_simp [hlogz_pos.ne']
  have hfw_log : f (w : ℝ) * Real.log (w : ℝ) = 1 := by
    dsimp [f]; field_simp [hlogw_pos.ne']
  have h_abel_split :
      (∑ k ∈ Finset.Ioc w z, f (k : ℝ) * primeLogDivCoeff k) -
          Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)) =
        f (z : ℝ) * E (z : ℝ) - f (w : ℝ) * E (w : ℝ) -
          ∫ t in (w : ℝ)..z, deriv f t * E t := by
    have hS_z : ∑ k ∈ Finset.Icc 0 z, primeLogDivCoeff k = Real.log (z : ℝ) + E (z : ℝ) := by
      dsimp [E, S]; rw [Nat.floor_natCast]; ring
    have hS_w : ∑ k ∈ Finset.Icc 0 w, primeLogDivCoeff k = Real.log (w : ℝ) + E (w : ℝ) := by
      dsimp [E, S]; rw [Nat.floor_natCast]; ring
    rw [h_abel, hS_z, hS_w, hS_split_int, hmain_int]
    linear_combination hfz_log - hfw_log
  have hEz : |E (z : ℝ)| ≤ C₁ := hC₁ (z : ℝ) (hw2.trans hwz_real)
  have hEw : |E (w : ℝ)| ≤ C₁ := hC₁ (w : ℝ) hw2
  have hfz_bound : |f (z : ℝ) * E (z : ℝ)| ≤ C₁ / Real.log (w : ℝ) := by
    rw [abs_mul, abs_of_pos (by dsimp [f]; positivity)]
    calc f (z : ℝ) * |E (z : ℝ)| ≤ f (z : ℝ) * C₁ := by gcongr
      _ ≤ f (w : ℝ) * C₁ := by
          gcongr
          dsimp [f]
          exact inv_anti₀ hlogw_pos hlogw_le_logz
      _ = C₁ / Real.log (w : ℝ) := by dsimp [f]; ring
  have hfw_bound : |f (w : ℝ) * E (w : ℝ)| ≤ C₁ / Real.log (w : ℝ) := by
    rw [abs_mul, abs_of_pos (by dsimp [f]; positivity)]
    calc f (w : ℝ) * |E (w : ℝ)| ≤ f (w : ℝ) * C₁ := by gcongr
      _ = C₁ / Real.log (w : ℝ) := by dsimp [f]; ring
  have hE_int_le : |∫ t in (w : ℝ)..z, deriv f t * E t| ≤ C₁ / Real.log (w : ℝ) := by
    calc |∫ t in (w : ℝ)..z, deriv f t * E t|
        ≤ C₁ * (1 / Real.log (w : ℝ) - 1 / Real.log (z : ℝ)) := hE_int_bound
      _ ≤ C₁ * (1 / Real.log (w : ℝ)) := by
          gcongr
          linarith [show (0 : ℝ) ≤ 1 / Real.log (z : ℝ) by positivity]
      _ = C₁ / Real.log (w : ℝ) := by ring
  have h_sum_eq :
      (∑ p ∈ z.primesBelow \ w.primesBelow, (1 / (p : ℝ))) -
          Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)) =
        ((∑ p ∈ z.primesBelow \ w.primesBelow, (1 / (p : ℝ))) -
          (∑ k ∈ Finset.Ioc w z, f (k : ℝ) * primeLogDivCoeff k)) +
        ((∑ k ∈ Finset.Ioc w z, f (k : ℝ) * primeLogDivCoeff k) -
          Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))) := by ring
  rw [h_sum_eq]
  have h1 := abs_add_le
    ((∑ p ∈ z.primesBelow \ w.primesBelow, (1 / (p : ℝ))) -
      (∑ k ∈ Finset.Ioc w z, f (k : ℝ) * primeLogDivCoeff k))
    ((∑ k ∈ Finset.Ioc w z, f (k : ℝ) * primeLogDivCoeff k) -
      Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)))
  have h2 := abs_sub (f (z : ℝ) * E (z : ℝ) - f (w : ℝ) * E (w : ℝ))
    (∫ t in (w : ℝ)..z, deriv f t * E t)
  have h3 := abs_sub (f (z : ℝ) * E (z : ℝ)) (f (w : ℝ) * E (w : ℝ))
  have h_part2 :
      |(∑ k ∈ Finset.Ioc w z, f (k : ℝ) * primeLogDivCoeff k) -
          Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))| ≤
        3 * C₁ / Real.log (w : ℝ) := by
    rw [h_abel_split]
    have hdiv3 : 3 * C₁ / Real.log (w : ℝ) =
        C₁ / Real.log (w : ℝ) + C₁ / Real.log (w : ℝ) + C₁ / Real.log (w : ℝ) := by ring
    linarith
  have hdiv : (3 * C₁ + 1) / Real.log (w : ℝ) =
      1 / Real.log (w : ℝ) + 3 * C₁ / Real.log (w : ℝ) := by
    ring
  linarith

/-! ### Internal Helpers for `A2_01a.3` (Mertens' Third Theorem) -/

private lemma integrableOn_exp_div_Ioi_one :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) / u) (Set.Ioi 1) := by
  refine (integrableOn_exp_neg_Ioi 1).mono' ?_ ?_
  · exact (((Real.continuous_exp.comp continuous_neg).continuousOn).div continuousOn_id
      fun x hx ↦ ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp hx))).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : (1 : ℝ) < u := hu
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (by linarith))]
    exact div_le_self (Real.exp_pos _).le hu1.le

private lemma intervalIntegrable_one_sub_exp_div_zero_one :
    IntervalIntegrable (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono' ?_ ?_
  · exact (((continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn).div
      continuousOn_id fun x hx ↦ (Set.mem_Ioc.mp hx).1.ne')).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have h2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [Real.norm_of_nonneg (div_nonneg (by linarith) hu0.le)]
    exact (div_le_one hu0).mpr (by linarith)

private lemma integrableOn_log_mul_exp_neg_Ioi_zero :
    IntegrableOn (fun u : ℝ ↦ Real.log u * Real.exp (-u)) (Set.Ioi 0) := by
  have h_union : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
    · intro hu; rcases le_or_gt u 1 with h | h; exact Or.inl ⟨hu, h⟩; exact Or.inr h
    · rintro (⟨hu, _⟩ | hu); exact hu; linarith
  rw [h_union]
  refine IntegrableOn.union ?_ ?_
  · have hrpow : IntervalIntegrable (fun u : ℝ ↦ 2 * u ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul 2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hrpow
    refine hrpow.mono' ?_ ?_
    · exact ((Real.continuousOn_log.mono fun x hx ↦ (Set.mem_Ioc.mp hx).1.ne').mul
        (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := hu.1
      have hu1 : u ≤ 1 := hu.2
      have hlog_np : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
      have hexp_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hsqrt_inv : -Real.log u ≤ 2 * u ^ (-(1 / 2 : ℝ)) := by
        have h1 : -Real.log u = 2 * Real.log (u ^ (-(1 / 2 : ℝ))) := by
          rw [Real.log_rpow hu0]; ring
        have h2 : Real.log (u ^ (-(1 / 2 : ℝ))) ≤ u ^ (-(1 / 2 : ℝ)) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 _)
        linarith
      rw [norm_mul, Real.norm_of_nonpos hlog_np, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hneg_log_nn : 0 ≤ -Real.log u := neg_nonneg.mpr hlog_np
      calc (-Real.log u) * Real.exp (-u)
          ≤ (-Real.log u) * 1 := by gcongr
        _ ≤ 2 * u ^ (-(1 / 2 : ℝ)) := by linarith
  · have hexp2 : IntegrableOn (fun u : ℝ ↦ 2 * Real.exp (-(1 / 2 : ℝ) * u)) (Set.Ioi 1) :=
      (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 1).const_mul 2
    refine hexp2.mono' ?_ ?_
    · exact ((Real.continuousOn_log.mono fun x hx ↦
          (by linarith [Set.mem_Ioi.mp hx] : x ≠ 0)).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu1 : (1 : ℝ) < u := hu
      have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu1.le
      have hlog_le : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < u)]
      have hu_exp : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
      have hmul : u * Real.exp (-u) ≤ 2 * Real.exp (-(1 / 2 : ℝ) * u) := by
        have h1 : Real.exp (-u) = Real.exp (-(1 / 2 : ℝ) * u) * Real.exp (-(u / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : u / 2 * Real.exp (-(u / 2)) ≤ 1 := by
          rw [Real.exp_neg]
          have : u / 2 * (Real.exp (u / 2))⁻¹ ≤ Real.exp (u / 2) * (Real.exp (u / 2))⁻¹ := by
            gcongr
          simpa [(Real.exp_pos _).ne'] using this
        rw [h1]
        nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * u)]
      rw [Real.norm_of_nonneg (mul_nonneg hlog_nn (Real.exp_pos _).le)]
      calc Real.log u * Real.exp (-u) ≤ u * Real.exp (-u) := by gcongr
        _ ≤ 2 * Real.exp (-(1 / 2 : ℝ) * u) := hmul

private lemma neg_eulerMascheroniConstant_eq_sub_integrals :
    -Real.eulerMascheroniConstant =
      (∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) / u) -
        ∫ u in (0 : ℝ)..1, (1 - Real.exp (-u)) / u := by
  rw [Real.eulerMascheroniConstant_eq_neg_integral_log, neg_neg]
  have hint_all := integrableOn_log_mul_exp_neg_Ioi_zero
  have hIoc_int : IntegrableOn (fun u : ℝ ↦ Real.log u * Real.exp (-u)) (Set.Ioc 0 1) :=
    hint_all.mono_set Set.Ioc_subset_Ioi_self
  have hIoi1_int : IntegrableOn (fun u : ℝ ↦ Real.log u * Real.exp (-u)) (Set.Ioi 1) :=
    hint_all.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have h_split :
      ∫ u in Set.Ioi (0 : ℝ), Real.log u * Real.exp (-u) =
        (∫ u in Set.Ioc (0 : ℝ) 1, Real.log u * Real.exp (-u)) +
          ∫ u in Set.Ioi (1 : ℝ), Real.log u * Real.exp (-u) := by
    have h_union : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
      · intro hu; rcases le_or_gt u 1 with h | h; exact Or.inl ⟨hu, h⟩; exact Or.inr h
      · rintro (⟨hu, _⟩ | hu); exact hu; linarith
    rw [h_union]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc_int hIoi1_int
  have h_left :
      ∫ u in Set.Ioc (0 : ℝ) 1, Real.log u * Real.exp (-u) =
        - ∫ u in (0 : ℝ)..1, (1 - Real.exp (-u)) / u := by
    have hg0 : IntervalIntegrable (fun u : ℝ ↦ Real.log u * Real.exp (-u)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hIoc_int
    have hg1 := intervalIntegrable_one_sub_exp_div_zero_one
    have hg_sum := hg0.add hg1
    set I_val : ℝ := ∫ u in (0 : ℝ)..1, (Real.log u * Real.exp (-u) + (1 - Real.exp (-u)) / u)
    have h_bound_eps : ∀ ε : ℝ, 0 < ε → ε < 1 → |I_val| ≤ 6 * ε ^ (1 / 2 : ℝ) + ε := by
      intro ε hε0 hε1
      have h0_ε_int : IntervalIntegrable
          (fun u : ℝ ↦ Real.log u * Real.exp (-u) + (1 - Real.exp (-u)) / u) volume 0 ε :=
        hg_sum.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hε0.le, hε1.le⟩))
      have h_ε_1_int : IntervalIntegrable
          (fun u : ℝ ↦ Real.log u * Real.exp (-u) + (1 - Real.exp (-u)) / u) volume ε 1 :=
        hg_sum.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hε0.le, hε1.le⟩) Set.right_mem_uIcc)
      have h_split_ε : I_val =
          (∫ u in (0 : ℝ)..ε, (Real.log u * Real.exp (-u) + (1 - Real.exp (-u)) / u)) +
            (∫ u in ε..1, (Real.log u * Real.exp (-u) + (1 - Real.exp (-u)) / u)) :=
        (intervalIntegral.integral_add_adjacent_intervals h0_ε_int h_ε_1_int).symm
      have h_ftc_ε :
          ∫ u in ε..1, (Real.log u * Real.exp (-u) + (1 - Real.exp (-u)) / u) =
            -(1 - Real.exp (-ε)) * Real.log ε := by
        have h_ftc : ∀ u ∈ Set.uIcc ε 1,
            HasDerivAt (fun x ↦ (1 - Real.exp (-x)) * Real.log x)
              (Real.log u * Real.exp (-u) + (1 - Real.exp (-u)) / u) u := by
          intro u hu
          rw [Set.uIcc_of_le hε1.le] at hu
          have hu0 : 0 < u := lt_of_lt_of_le hε0 hu.1
          have hd1 : HasDerivAt (fun x ↦ 1 - Real.exp (-x)) (Real.exp (-u)) u := by
            have := (hasDerivAt_neg u).exp
            simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub this
          have hd2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu0.ne'
          refine (hd1.mul hd2).congr_deriv ?_
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_ftc h_ε_1_int, Real.log_one, mul_zero,
          zero_sub]
        ring
      have h_tail_ε :
          |∫ u in (0 : ℝ)..ε, (Real.log u * Real.exp (-u) + (1 - Real.exp (-u)) / u)| ≤
            4 * ε ^ (1 / 2 : ℝ) + ε := by
        have h_abs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hε0.le
          (f := fun u ↦ Real.log u * Real.exp (-u) + (1 - Real.exp (-u)) / u)
        have hrpow_int : IntervalIntegrable (fun u : ℝ ↦ 2 * u ^ (-(1 / 2 : ℝ)) + 1) volume 0 ε :=
          ((intervalIntegral.intervalIntegrable_rpow'
            (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul 2).add
            (_root_.intervalIntegrable_const)
        have h_mono :
            ∫ u in (0 : ℝ)..ε, |Real.log u * Real.exp (-u) + (1 - Real.exp (-u)) / u| ≤
              ∫ u in (0 : ℝ)..ε, (2 * u ^ (-(1 / 2 : ℝ)) + 1) := by
          refine intervalIntegral.integral_mono_on hε0.le h0_ε_int.abs hrpow_int fun u hu ↦ ?_
          rcases eq_or_lt_of_le hu.1 with rfl | hu0
          · simp
          · have hu1 : u ≤ 1 := hu.2.trans hε1.le
            have hlog_np : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
            have hexp_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have hsqrt_inv : -Real.log u ≤ 2 * u ^ (-(1 / 2 : ℝ)) := by
              have h1 : -Real.log u = 2 * Real.log (u ^ (-(1 / 2 : ℝ))) := by
                rw [Real.log_rpow hu0]; ring
              have h2 : Real.log (u ^ (-(1 / 2 : ℝ))) ≤ u ^ (-(1 / 2 : ℝ)) - 1 :=
                Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 _)
              linarith
            have h_t1 : |Real.log u * Real.exp (-u)| ≤ 2 * u ^ (-(1 / 2 : ℝ)) := by
              rw [abs_mul, abs_of_nonpos hlog_np, abs_of_pos (Real.exp_pos _)]
              have hneg_nn : 0 ≤ -Real.log u := neg_nonneg.mpr hlog_np
              calc (-Real.log u) * Real.exp (-u) ≤ (-Real.log u) * 1 := by gcongr
                _ ≤ 2 * u ^ (-(1 / 2 : ℝ)) := by linarith
            have h_t2 : |(1 - Real.exp (-u)) / u| ≤ 1 := by
              have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
              rw [abs_of_nonneg (div_nonneg (by linarith) hu0.le)]
              exact (div_le_one hu0).mpr (by linarith)
            exact (abs_add_le _ _).trans (add_le_add h_t1 h_t2)
        have h_eval_rpow :
            ∫ u in (0 : ℝ)..ε, (2 * u ^ (-(1 / 2 : ℝ)) + 1) = 4 * ε ^ (1 / 2 : ℝ) + ε := by
          have hr1 : IntervalIntegrable (fun u : ℝ ↦ 2 * u ^ (-(1 / 2 : ℝ))) volume 0 ε :=
            (intervalIntegral.intervalIntegrable_rpow'
              (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul 2
          rw [intervalIntegral.integral_add hr1 (_root_.intervalIntegrable_const),
            intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))),
            intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
            Real.zero_rpow (by norm_num)]
          norm_num
          ring
        exact h_abs.trans (h_mono.trans_eq h_eval_rpow)
      have h_bd_ε : |-(1 - Real.exp (-ε)) * Real.log ε| ≤ 2 * ε ^ (1 / 2 : ℝ) := by
        have h1 : 0 ≤ 1 - Real.exp (-ε) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
        have h2 : 1 - Real.exp (-ε) ≤ ε := by linarith [Real.add_one_le_exp (-ε)]
        have hlog_np : Real.log ε ≤ 0 := Real.log_nonpos hε0.le hε1.le
        have hsqrt_inv : -Real.log ε ≤ 2 * ε ^ (-(1 / 2 : ℝ)) := by
          have ha : -Real.log ε = 2 * Real.log (ε ^ (-(1 / 2 : ℝ))) := by
            rw [Real.log_rpow hε0]; ring
          have hb : Real.log (ε ^ (-(1 / 2 : ℝ))) ≤ ε ^ (-(1 / 2 : ℝ)) - 1 :=
            Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hε0 _)
          linarith
        have hmul_pow : ε * ε ^ (-(1 / 2 : ℝ)) = ε ^ (1 / 2 : ℝ) := by
          nth_rw 1 [← Real.rpow_one ε]
          rw [← Real.rpow_add hε0]
          norm_num
        rw [abs_mul, abs_neg, abs_of_nonneg h1, abs_of_nonpos hlog_np]
        calc (1 - Real.exp (-ε)) * (-Real.log ε)
            ≤ ε * (2 * ε ^ (-(1 / 2 : ℝ))) := by
              gcongr
              exact neg_nonneg.mpr hlog_np
          _ = 2 * (ε * ε ^ (-(1 / 2 : ℝ))) := by ring
          _ = 2 * ε ^ (1 / 2 : ℝ) := by rw [hmul_pow]
      rw [h_split_ε, h_ftc_ε]
      calc |(∫ u in (0 : ℝ)..ε, (Real.log u * Real.exp (-u) + (1 - Real.exp (-u)) / u)) +
              (-(1 - Real.exp (-ε)) * Real.log ε)|
          ≤ |∫ u in (0 : ℝ)..ε, (Real.log u * Real.exp (-u) + (1 - Real.exp (-u)) / u)| +
              |-(1 - Real.exp (-ε)) * Real.log ε| := abs_add_le _ _
        _ ≤ (4 * ε ^ (1 / 2 : ℝ) + ε) + 2 * ε ^ (1 / 2 : ℝ) := add_le_add h_tail_ε h_bd_ε
        _ = 6 * ε ^ (1 / 2 : ℝ) + ε := by ring
    have h_zero : I_val = 0 := by
      by_contra hne
      have hI_pos : 0 < |I_val| := abs_pos.mpr hne
      set ε := min (1 / 2 : ℝ) ((|I_val| / 14) ^ 2)
      have hε_pos : 0 < ε := lt_min (by norm_num) (sq_pos_of_pos (by positivity))
      have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hε_le_sq : ε ≤ (|I_val| / 14) ^ 2 := min_le_right _ _
      have h_sqrt : ε ^ (1 / 2 : ℝ) ≤ |I_val| / 14 := by
        rw [← Real.sqrt_eq_rpow]
        calc Real.sqrt ε ≤ Real.sqrt ((|I_val| / 14) ^ 2) := Real.sqrt_le_sqrt hε_le_sq
          _ = |I_val| / 14 := Real.sqrt_sq (by positivity)
      have hε_le_sqrt : ε ≤ ε ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        have hε_le1 : ε ≤ 1 := hε_lt1.le
        have := Real.sqrt_le_sqrt (show ε ^ 2 ≤ ε by nlinarith)
        rwa [Real.sqrt_sq hε_pos.le] at this
      have hb := h_bound_eps ε hε_pos hε_lt1
      linarith
    have h_add : I_val = (∫ u in (0 : ℝ)..1, Real.log u * Real.exp (-u)) +
        ∫ u in (0 : ℝ)..1, (1 - Real.exp (-u)) / u :=
      intervalIntegral.integral_add hg0 hg1
    rw [← intervalIntegral.integral_of_le zero_le_one]
    linarith
  have h_right :
      ∫ u in Set.Ioi (1 : ℝ), Real.log u * Real.exp (-u) =
        ∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) / u := by
    have h_diff_int : IntegrableOn (fun u : ℝ ↦ Real.log u * Real.exp (-u) - Real.exp (-u) / u)
        (Set.Ioi 1) := hIoi1_int.sub integrableOn_exp_div_Ioi_one
    have h_tend_lhs :
        Tendsto (fun R : ℝ ↦ ∫ u in (1 : ℝ)..R, (Real.log u * Real.exp (-u) - Real.exp (-u) / u))
          atTop (𝓝 (∫ u in Set.Ioi (1 : ℝ), (Real.log u * Real.exp (-u) - Real.exp (-u) / u))) :=
      intervalIntegral_tendsto_integral_Ioi 1 h_diff_int tendsto_id
    have h_eq_ev :
        (fun R : ℝ ↦ ∫ u in (1 : ℝ)..R, (Real.log u * Real.exp (-u) - Real.exp (-u) / u)) =ᶠ[atTop]
          (fun R : ℝ ↦ -Real.exp (-R) * Real.log R) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have h_ftc : ∀ u ∈ Set.uIcc (1 : ℝ) R,
          HasDerivAt (fun x ↦ (-Real.exp (-x)) * Real.log x)
            (Real.log u * Real.exp (-u) - Real.exp (-u) / u) u := by
        intro u hu
        rw [Set.uIcc_of_le hR] at hu
        have hu0 : 0 < u := by linarith [hu.1]
        have hd1 : HasDerivAt (fun x ↦ -Real.exp (-x)) (Real.exp (-u)) u := by
          have := (hasDerivAt_neg u).exp
          simpa using this.fun_neg
        have hd2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu0.ne'
        refine (hd1.mul hd2).congr_deriv ?_
        ring
      have h_int_R : IntervalIntegrable
          (fun u : ℝ ↦ Real.log u * Real.exp (-u) - Real.exp (-u) / u) volume 1 R :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
          (h_diff_int.mono_set Set.Ioc_subset_Ioi_self)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_ftc h_int_R, Real.log_one, mul_zero,
        sub_zero]
    have h_tend_rhs : Tendsto (fun R : ℝ ↦ -Real.exp (-R) * Real.log R) atTop (𝓝 0) := by
      have h_exp_tend : Tendsto (fun R : ℝ ↦ (2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * R)) atTop (𝓝 0) := by
        have h0 := Real.tendsto_exp_atBot.comp
          ((tendsto_const_mul_atBot_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)).mpr tendsto_id)
        convert h0.const_mul (2 : ℝ) using 1
        · funext R; simp only [Function.comp_apply, id_eq]; ring_nf
        · norm_num
      refine squeeze_zero_norm' ?_ h_exp_tend
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hR_pos : 0 < R := by linarith
      have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR
      have hlog_le : Real.log R ≤ R := by linarith [Real.log_le_sub_one_of_pos hR_pos]
      have hR_exp : R / 2 ≤ Real.exp (R / 2) := by linarith [Real.add_one_le_exp (R / 2)]
      rw [norm_mul, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hlog_nn]
      have h1 : Real.exp (-R) = Real.exp (-(1 / 2 : ℝ) * R) * Real.exp (-(R / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : R / 2 * Real.exp (-(R / 2)) ≤ 1 := by
        rw [Real.exp_neg]
        have : R / 2 * (Real.exp (R / 2))⁻¹ ≤ Real.exp (R / 2) * (Real.exp (R / 2))⁻¹ := by gcongr
        simpa [(Real.exp_pos _).ne'] using this
      calc Real.exp (-R) * Real.log R ≤ Real.exp (-R) * R := by gcongr
        _ = Real.exp (-(1 / 2 : ℝ) * R) * (2 * (R / 2 * Real.exp (-(R / 2)))) := by rw [h1]; ring
        _ ≤ Real.exp (-(1 / 2 : ℝ) * R) * (2 * 1) := by gcongr
        _ = 2 * Real.exp (-(1 / 2 : ℝ) * R) := by ring
    have h_zero : ∫ u in Set.Ioi (1 : ℝ), (Real.log u * Real.exp (-u) - Real.exp (-u) / u) = 0 :=
      tendsto_nhds_unique (h_tend_lhs.congr' h_eq_ev) h_tend_rhs
    rw [integral_sub hIoi1_int integrableOn_exp_div_Ioi_one] at h_zero
    linarith
  rw [h_split, h_left, h_right]
  ring

private lemma abs_sum_Ioc_mul_primeLogDivCoeff_sub_integral_le
    {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) {C₁ : ℝ} (_hC₁_nn : 0 ≤ C₁)
    (hC₁ : ∀ t : ℝ, 2 ≤ t → |(∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLogDivCoeff k) - Real.log t| ≤ C₁)
    {f f' : ℝ → ℝ}
    (hf_deriv : ∀ t ∈ Set.Icc (a : ℝ) b, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc (a : ℝ) b))
    (hf_nn : ∀ t ∈ Set.Icc (a : ℝ) b, 0 ≤ f t)
    (hf'_nonpos : ∀ t ∈ Set.Icc (a : ℝ) b, f' t ≤ 0) :
    |(∑ k ∈ Finset.Ioc a b, f (k : ℝ) * primeLogDivCoeff k) -
        ∫ t in (a : ℝ)..b, f t / t| ≤ 2 * C₁ * f (a : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hab_real : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  let S : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLogDivCoeff k
  let E : ℝ → ℝ := fun t ↦ S t - Real.log t
  have hf_deriv_eq : ∀ t ∈ Set.Icc (a : ℝ) b, deriv f t = f' t :=
    fun t ht ↦ (hf_deriv t ht).deriv
  have hf_cont : ContinuousOn f (Set.Icc (a : ℝ) b) :=
    fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt
  have h_abel := sum_mul_eq_sub_sub_integral_mul' primeLogDivCoeff hab
    (fun t ht ↦ (hf_deriv t ht).differentiableAt)
    ((hf'_cont.congr fun t ht ↦ hf_deriv_eq t ht).integrableOn_Icc)
  have hS_int : IntervalIntegrable (fun t ↦ deriv f t * S t) volume (a : ℝ) b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab_real]
    exact integrableOn_mul_sum_Icc primeLogDivCoeff ha_pos.le
      ((hf'_cont.congr fun t ht ↦ hf_deriv_eq t ht).integrableOn_Icc)
  have hlog_int : IntervalIntegrable (fun t ↦ deriv f t * Real.log t) volume (a : ℝ) b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab_real]
    have hcont : ContinuousOn (fun t ↦ f' t * Real.log t) (Set.Icc (a : ℝ) b) :=
      hf'_cont.mul (Real.continuousOn_log.mono fun t ht ↦ (by linarith [ha2.trans ht.1] : t ≠ 0))
    exact (hcont.congr fun t ht ↦ by rw [hf_deriv_eq t ht]).integrableOn_Icc
  have hE_int : IntervalIntegrable (fun t ↦ deriv f t * E t) volume (a : ℝ) b := by
    have hfun : (fun t ↦ deriv f t * E t) = (fun t ↦ deriv f t * S t - deriv f t * Real.log t) := by
      ext t; dsimp [E]; ring
    rw [hfun]
    exact hS_int.sub hlog_int
  have hft_int : IntervalIntegrable (fun t ↦ f t * t⁻¹) volume (a : ℝ) b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab_real]
    have hinv_cont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc (a : ℝ) b) :=
      continuousOn_id.inv₀ fun t ht ↦ ne_of_gt (lt_of_lt_of_le (by norm_num) (ha2.trans ht.1))
    exact (hf_cont.mul hinv_cont).integrableOn_Icc
  have h_ibp :
      ∫ t in (a : ℝ)..b, (deriv f t * Real.log t + f t * t⁻¹) =
        f (b : ℝ) * Real.log (b : ℝ) - f (a : ℝ) * Real.log (a : ℝ) := by
    have hd : ∀ t ∈ Set.uIcc (a : ℝ) b,
        HasDerivAt (fun x ↦ f x * Real.log x) (deriv f t * Real.log t + f t * t⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le hab_real] at ht
      have ht2 : 2 ≤ t := ha2.trans ht.1
      have hf_d : HasDerivAt f (deriv f t) t := by rw [hf_deriv_eq t ht]; exact hf_deriv t ht
      exact hf_d.mul (Real.hasDerivAt_log (by linarith))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hlog_int.add hft_int)
  have hS_split_int :
      ∫ t in Set.Ioc (a : ℝ) b, deriv f t * S t =
        (∫ t in (a : ℝ)..b, deriv f t * Real.log t) + ∫ t in (a : ℝ)..b, deriv f t * E t := by
    rw [← intervalIntegral.integral_of_le hab_real, ← intervalIntegral.integral_add hlog_int hE_int]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [E]; ring
  have hE_int_bound :
      |∫ t in (a : ℝ)..b, deriv f t * E t| ≤ C₁ * (f (a : ℝ) - f (b : ℝ)) := by
    have h_abs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := (a : ℝ))
      (b := b) (f := fun t ↦ deriv f t * E t) hab_real
    have h_g_int : IntervalIntegrable (fun t ↦ C₁ * (-f' t)) volume (a : ℝ) b :=
      (hf'_cont.neg.const_mul C₁).intervalIntegrable_of_Icc hab_real
    have h_mono :
        ∫ t in (a : ℝ)..b, |deriv f t * E t| ≤ ∫ t in (a : ℝ)..b, C₁ * (-f' t) := by
      refine intervalIntegral.integral_mono_on hab_real hE_int.abs h_g_int fun t ht ↦ ?_
      have ht2 : 2 ≤ t := ha2.trans ht.1
      rw [hf_deriv_eq t ht, abs_mul, abs_of_nonpos (hf'_nonpos t ht)]
      exact (mul_le_mul_of_nonneg_left (hC₁ t ht2) (neg_nonneg.mpr (hf'_nonpos t ht))).trans_eq
        (mul_comm _ _)
    have h_ftc : ∫ t in (a : ℝ)..b, C₁ * (-f' t) = C₁ * (f (a : ℝ) - f (b : ℝ)) := by
      have hd : ∀ t ∈ Set.uIcc (a : ℝ) b,
          HasDerivAt (fun x ↦ -(C₁ * f x)) (C₁ * (-f' t)) t := by
        intro t ht
        rw [Set.uIcc_of_le hab_real] at ht
        exact ((hf_deriv t ht).const_mul C₁).neg.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd h_g_int]
      ring
    exact h_abs.trans (h_mono.trans_eq h_ftc)
  have hS_b : ∑ k ∈ Finset.Icc 0 b, primeLogDivCoeff k = Real.log (b : ℝ) + E (b : ℝ) := by
    dsimp [E, S]; rw [Nat.floor_natCast]; ring
  have hS_a : ∑ k ∈ Finset.Icc 0 a, primeLogDivCoeff k = Real.log (a : ℝ) + E (a : ℝ) := by
    dsimp [E, S]; rw [Nat.floor_natCast]; ring
  have h_id :
      (∑ k ∈ Finset.Ioc a b, f (k : ℝ) * primeLogDivCoeff k) - ∫ t in (a : ℝ)..b, f t / t =
        f (b : ℝ) * E (b : ℝ) - f (a : ℝ) * E (a : ℝ) - ∫ t in (a : ℝ)..b, deriv f t * E t := by
    have hft_div : ∫ t in (a : ℝ)..b, f t / t = ∫ t in (a : ℝ)..b, f t * t⁻¹ := by
      refine intervalIntegral.integral_congr fun t _ ↦ div_eq_mul_inv _ _
    rw [hft_div]
    rw [intervalIntegral.integral_add hlog_int hft_int] at h_ibp
    rw [h_abel, hS_b, hS_a, hS_split_int]
    linarith
  rw [h_id]
  have ha_mem : (a : ℝ) ∈ Set.Icc (a : ℝ) b := ⟨le_rfl, hab_real⟩
  have hb_mem : (b : ℝ) ∈ Set.Icc (a : ℝ) b := ⟨hab_real, le_rfl⟩
  have hfb_nn : 0 ≤ f (b : ℝ) := hf_nn (b : ℝ) hb_mem
  have hfa_nn : 0 ≤ f (a : ℝ) := hf_nn (a : ℝ) ha_mem
  have hfb_le_fa : f (b : ℝ) ≤ f (a : ℝ) := by
    have h_ftc : ∫ t in (a : ℝ)..b, f' t = f (b : ℝ) - f (a : ℝ) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hf_deriv t (Set.uIcc_of_le hab_real ▸ ht))
        (hf'_cont.intervalIntegrable_of_Icc hab_real)
    have h_nn : 0 ≤ ∫ t in (a : ℝ)..b, -f' t :=
      intervalIntegral.integral_nonneg hab_real fun t ht ↦ neg_nonneg.mpr (hf'_nonpos t ht)
    rw [intervalIntegral.integral_neg] at h_nn
    linarith
  have hEb : |E (b : ℝ)| ≤ C₁ := hC₁ (b : ℝ) (ha2.trans hab_real)
  have hEa : |E (a : ℝ)| ≤ C₁ := hC₁ (a : ℝ) ha2
  have h1 := abs_sub (f (b : ℝ) * E (b : ℝ) - f (a : ℝ) * E (a : ℝ))
    (∫ t in (a : ℝ)..b, deriv f t * E t)
  have h2 := abs_sub (f (b : ℝ) * E (b : ℝ)) (f (a : ℝ) * E (a : ℝ))
  rw [abs_mul, abs_of_nonneg hfb_nn] at h2
  rw [abs_mul, abs_of_nonneg hfa_nn] at h2
  have h_fbE : f (b : ℝ) * |E (b : ℝ)| ≤ C₁ * f (b : ℝ) := by
    calc f (b : ℝ) * |E (b : ℝ)| ≤ f (b : ℝ) * C₁ := by gcongr
      _ = C₁ * f (b : ℝ) := mul_comm _ _
  have h_faE : f (a : ℝ) * |E (a : ℝ)| ≤ C₁ * f (a : ℝ) := by
    calc f (a : ℝ) * |E (a : ℝ)| ≤ f (a : ℝ) * C₁ := by gcongr
      _ = C₁ * f (a : ℝ) := mul_comm _ _
  have h_intE : |∫ t in (a : ℝ)..b, deriv f t * E t| ≤ C₁ * (f (a : ℝ) - f (b : ℝ)) :=
    hE_int_bound
  linarith

private lemma tsum_nat_rpow_neg_bounds {s : ℝ} (hs : 1 < s) :
    1 / (s - 1) ≤ ∑' n : ℕ, (n : ℝ) ^ (-s) ∧
      ∑' n : ℕ, (n : ℝ) ^ (-s) ≤ 1 + 1 / (s - 1) := by
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-s)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have h0 : (0 : ℝ) ^ (-s) = 0 := Real.zero_rpow (by linarith)
  have h1_s : (1 - s) ≠ 0 := by linarith
  have h_step : ∀ n : ℕ, 1 ≤ n →
      ((n + 1 : ℕ) : ℝ) ^ (-s) ≤ ∫ t in (n : ℝ)..(n + 1 : ℕ), t ^ (-s) ∧
        ∫ t in (n : ℝ)..(n + 1 : ℕ), t ^ (-s) ≤ (n : ℝ) ^ (-s) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-s)) (Set.Icc (n : ℝ) (n + 1 : ℕ)) :=
      fun t ht ↦ (Real.continuousAt_rpow_const t (-s) (Or.inl (by linarith [ht.1]))).continuousWithinAt
    have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (-s)) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
      hcont.intervalIntegrable_of_Icc hn_le
    have hlen : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    constructor
    · have hconst : ∫ t in (n : ℝ)..(n + 1 : ℕ), ((n + 1 : ℕ) : ℝ) ^ (-s) = ((n + 1 : ℕ) : ℝ) ^ (-s) := by
        rw [intervalIntegral.integral_const, hlen, smul_eq_mul, one_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hn_le
        (_root_.intervalIntegrable_const (c := ((n + 1 : ℕ) : ℝ) ^ (-s)) (μ := volume))
        hint fun t ht ↦ ?_
      exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by linarith)
    · have hconst : ∫ t in (n : ℝ)..(n + 1 : ℕ), (n : ℝ) ^ (-s) = (n : ℝ) ^ (-s) := by
        rw [intervalIntegral.integral_const, hlen, smul_eq_mul, one_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hn_le hint
        (_root_.intervalIntegrable_const (c := (n : ℝ) ^ (-s)) (μ := volume))
        fun t ht ↦ ?_
      exact Real.rpow_le_rpow_of_nonpos hn_pos ht.1 (by linarith)
  have h_sum_ineq : ∀ K : ℕ, 1 ≤ K →
      (∑ n ∈ Finset.Icc 2 (K + 1), (n : ℝ) ^ (-s)) ≤
          (1 - ((K + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) ∧
        (1 - ((K + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) ≤
          ∑ n ∈ Finset.Icc 1 K, (n : ℝ) ^ (-s) := by
    intro K hK
    have hint_all : ∀ k ∈ Finset.Icc 1 K,
        IntervalIntegrable (fun t : ℝ ↦ t ^ (-s)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-s)) (Set.Icc (k : ℝ) (k + 1 : ℕ)) :=
        fun t ht ↦ (Real.continuousAt_rpow_const t (-s)
          (Or.inl (by linarith [ht.1, show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1]))).continuousWithinAt
      exact hcont.intervalIntegrable_of_Icc hk_le
    have hsum_int :
        ∑ k ∈ Finset.Icc 1 K, ∫ t in (k : ℝ)..(k + 1 : ℕ), t ^ (-s) =
          ∫ t in (1 : ℝ)..(K + 1 : ℕ), t ^ (-s) := by
      have hint_step : ∀ k : ℕ, 1 ≤ k →
          IntervalIntegrable (fun t : ℝ ↦ t ^ (-s)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
        intro k hk1
        have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-s)) (Set.Icc (k : ℝ) (k + 1 : ℕ)) :=
          fun t ht ↦ (Real.continuousAt_rpow_const t (-s)
            (Or.inl (by linarith [ht.1, show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1]))).continuousWithinAt
        exact hcont.intervalIntegrable_of_Icc hk_le
      have hint_one : ∀ M : ℕ, 1 ≤ M →
          IntervalIntegrable (fun t : ℝ ↦ t ^ (-s)) volume (1 : ℝ) ((M + 1 : ℕ) : ℝ) := by
        intro M _
        have h1M : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + 1)
        have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-s)) (Set.Icc (1 : ℝ) (M + 1 : ℕ)) :=
          fun t ht ↦ (Real.continuousAt_rpow_const t (-s)
            (Or.inl (by linarith [ht.1]))).continuousWithinAt
        exact hcont.intervalIntegrable_of_Icc h1M
      clear hint_all
      induction K, hK using Nat.le_induction with
      | base => simp; norm_num
      | succ M hM ih =>
        have h_eq : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [h_eq, Finset.sum_insert (by simp), ih, add_comm]
        exact intervalIntegral.integral_add_adjacent_intervals (hint_one M hM)
          (hint_step (M + 1) (by omega))
    have h_eval :
        ∫ t in (1 : ℝ)..(K + 1 : ℕ), t ^ (-s) = (1 - ((K + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
      have h1K : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + 1)
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-s)) (Set.Icc (1 : ℝ) (K + 1 : ℕ)) :=
        fun t ht ↦ (Real.continuousAt_rpow_const t (-s)
          (Or.inl (by linarith [ht.1]))).continuousWithinAt
      have hd : ∀ t ∈ Set.uIcc (1 : ℝ) (K + 1 : ℕ),
          HasDerivAt (fun x : ℝ ↦ x ^ (1 - s) / (1 - s)) (t ^ (-s)) t := by
        intro t ht
        rw [Set.uIcc_of_le h1K] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        have h := ((Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl ht0.ne')).div_const (1 - s))
        refine h.congr_deriv ?_
        have hexp : 1 - s - 1 = -s := by ring
        rw [hexp]
        field_simp [h1_s]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc h1K)]
      rw [Real.one_rpow]
      field_simp [h1_s, show s - 1 ≠ 0 by linarith]
      ring
    have h_low :
        ∑ n ∈ Finset.Icc 2 (K + 1), (n : ℝ) ^ (-s) =
          ∑ n ∈ Finset.Icc 1 K, ((n + 1 : ℕ) : ℝ) ^ (-s) := by
      refine Finset.sum_bij (fun n _ ↦ n - 1)
        (fun n hn ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hn; omega))
        (fun n₁ hn₁ n₂ hn₂ h ↦ by rw [Finset.mem_Icc] at hn₁ hn₂; omega)
        (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hm; omega), by omega⟩)
        (fun n hn ↦ by rw [Finset.mem_Icc] at hn; rw [Nat.sub_add_cancel (by omega)])
    rw [← h_eval, ← hsum_int, h_low]
    exact ⟨Finset.sum_le_sum fun n hn ↦ (h_step n (Finset.mem_Icc.mp hn).1).1,
      Finset.sum_le_sum fun n hn ↦ (h_step n (Finset.mem_Icc.mp hn).1).2⟩
  have h_lim_mid :
      Tendsto (fun K : ℕ ↦ (1 - ((K + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1)) atTop
        (𝓝 (1 / (s - 1))) := by
    have h_rpow0 : Tendsto (fun x : ℝ ↦ x ^ (-(s - 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have h_rpow : Tendsto (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ (1 - s)) atTop (𝓝 0) := by
      refine (h_rpow0.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr
        fun K ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      congr 1; ring
    simpa only [sub_zero, one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h_rpow).div_const (s - 1)
  have h_lim_right :
      Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.Icc 1 K, (n : ℝ) ^ (-s)) atTop
        (𝓝 (∑' n : ℕ, (n : ℝ) ^ (-s))) := by
    have h_tsum := (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    refine h_tsum.congr' (Filter.eventually_atTop.mpr ⟨1, fun K _ ↦ ?_⟩)
    simp only [Function.comp_apply]
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ K + 1), Finset.range_one,
      Finset.sum_singleton, Nat.cast_zero, h0, zero_add]
    rfl
  have h_lim_left :
      Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.Icc 2 (K + 1), (n : ℝ) ^ (-s)) atTop
        (𝓝 ((∑' n : ℕ, (n : ℝ) ^ (-s)) - 1)) := by
    have h_tsum := ((hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 2)).sub_const 1
    refine h_tsum.congr' (Filter.eventually_atTop.mpr ⟨1, fun K _ ↦ ?_⟩)
    simp only [Function.comp_apply]
    have h_split : ∑ n ∈ Finset.range (K + 2), (n : ℝ) ^ (-s) =
        (∑ n ∈ Finset.range 2, (n : ℝ) ^ (-s)) + ∑ n ∈ Finset.Icc 2 (K + 1), (n : ℝ) ^ (-s) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ K + 2)]
      rfl
    have h_r2 : ∑ n ∈ Finset.range 2, (n : ℝ) ^ (-s) = 1 := by
      rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, h0,
        zero_add, Nat.cast_one, Real.one_rpow]
    rw [h_split, h_r2]
    ring
  have h_le1 : 1 / (s - 1) ≤ ∑' n : ℕ, (n : ℝ) ^ (-s) :=
    le_of_tendsto_of_tendsto' h_lim_mid h_lim_right fun K ↦ by
      rcases eq_or_lt_of_le (Nat.zero_le K) with hK0 | hK
      · subst hK0
        have hemp : Finset.Icc 1 0 = ∅ := rfl
        simp only [zero_add, Nat.cast_one, Real.one_rpow, sub_self, zero_div, hemp,
          Finset.sum_empty, le_refl]
      · exact (h_sum_ineq K hK).2
  have h_le2 : (∑' n : ℕ, (n : ℝ) ^ (-s)) - 1 ≤ 1 / (s - 1) :=
    le_of_tendsto_of_tendsto h_lim_left h_lim_mid
      (Filter.eventually_atTop.mpr ⟨1, fun K hK ↦ (h_sum_ineq K hK).1⟩)
  exact ⟨h_le1, by linarith⟩

private lemma neg_log_one_sub_diff_bound {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    0 ≤ (-Real.log (1 - b) - b) - (-Real.log (1 - a) - a) ∧
      (-Real.log (1 - b) - b) - (-Real.log (1 - a) - a) ≤ 2 * b * (b - a) := by
  let g : ℝ → ℝ := fun x ↦ -Real.log (1 - x) - x
  have hg_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt g (x / (1 - x)) x := by
    intro x hx
    have hx1 : 0 < 1 - x := by linarith [hx.2, hb]
    have hd1 : HasDerivAt (fun y ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have hd2 : HasDerivAt (fun y ↦ -Real.log (1 - y)) (-((-1) / (1 - x))) x :=
      ((Real.hasDerivAt_log hx1.ne').comp x hd1).fun_neg.congr_deriv (by ring)
    refine (hd2.fun_sub (hasDerivAt_id x)).congr_deriv ?_
    field_simp [hx1.ne']
    ring
  have hg_diffOn : DifferentiableOn ℝ g (Set.Icc a b) :=
    fun x hx ↦ (hg_deriv x hx).differentiableAt.differentiableWithinAt
  have h_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ deriv g x := by
    intro x hx
    rw [(hg_deriv x hx).deriv]
    exact div_nonneg (ha.trans hx.1) (by linarith [hx.2, hb])
  have h_ub : ∀ x ∈ interior (Set.Icc a b), deriv g x ≤ 2 * b := by
    intro x hx
    have hx' := interior_subset hx
    rw [(hg_deriv x hx').deriv]
    have hx1 : 1 / 2 ≤ 1 - x := by linarith [hx'.2, hb]
    have hx_le_b : x ≤ b := hx'.2
    calc x / (1 - x) ≤ b / (1 / 2) := div_le_div₀ (by linarith) hx_le_b (by norm_num) hx1
      _ = 2 * b := by ring
  have h_lb : ∀ x ∈ interior (Set.Icc a b), 0 ≤ deriv g x :=
    fun x hx ↦ h_nonneg x (interior_subset hx)
  have h1 := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hg_diffOn.continuousOn
    (hg_diffOn.mono interior_subset) h_lb a (Set.left_mem_Icc.mpr hab) b
    (Set.right_mem_Icc.mpr hab) hab
  have h2 := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hg_diffOn.continuousOn
    (hg_diffOn.mono interior_subset) h_ub a (Set.left_mem_Icc.mpr hab) b
    (Set.right_mem_Icc.mpr hab) hab
  rw [zero_mul] at h1
  exact ⟨h1, h2⟩

private lemma quad_low_sum_le
    {N : ℕ} {δ s C_sq : ℝ} (hδ_pos : 0 < δ) (hs : s = 1 + δ)
    (hC_sq : C_sq = ∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ 2) :
    |∑ p ∈ N.primesBelow, ((Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) -
        (Real.log (1 - (p : ℝ) ^ (-s)) + (p : ℝ) ^ (-s)))| ≤ 2 * C_sq * δ := by
  calc |∑ p ∈ N.primesBelow, ((Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) -
          (Real.log (1 - (p : ℝ) ^ (-s)) + (p : ℝ) ^ (-s)))|
      ≤ ∑ p ∈ N.primesBelow, |(Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) -
          (Real.log (1 - (p : ℝ) ^ (-s)) + (p : ℝ) ^ (-s))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ N.primesBelow, 2 * δ * (Real.log (p : ℝ) / (p : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp_prime := (Nat.mem_primesBelow.mp hp).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have ha_nn : 0 ≤ (p : ℝ) ^ (-s) := (Real.rpow_pos_of_pos hp_pos _).le
        have hb_le : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        have hab : (p : ℝ) ^ (-s) ≤ 1 / (p : ℝ) := by
          have h1 : (p : ℝ) ^ (-s) ≤ (p : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          rwa [Real.rpow_neg_one, ← one_div] at h1
        have hnb := neg_log_one_sub_diff_bound ha_nn hab hb_le
        have h_eq :
            (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) -
                (Real.log (1 - (p : ℝ) ^ (-s)) + (p : ℝ) ^ (-s)) =
              -((-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)) -
                (-Real.log (1 - (p : ℝ) ^ (-s)) - (p : ℝ) ^ (-s))) := by ring
        rw [h_eq, abs_neg, abs_of_nonneg hnb.1]
        have h_diff_exp : 1 / (p : ℝ) - (p : ℝ) ^ (-s) ≤ δ * Real.log (p : ℝ) / (p : ℝ) := by
          have h_ps : (p : ℝ) ^ (-s) = (1 / (p : ℝ)) * Real.exp (-δ * Real.log (p : ℝ)) := by
            rw [Real.rpow_def_of_pos hp_pos,
              show Real.log (p : ℝ) * (-s) = -Real.log (p : ℝ) + -δ * Real.log (p : ℝ) by
                rw [hs]; ring,
              Real.exp_add, Real.exp_neg, Real.exp_log hp_pos, one_div]
          rw [h_ps]
          have h_exp_lb : 1 - δ * Real.log (p : ℝ) ≤ Real.exp (-δ * Real.log (p : ℝ)) := by
            linarith [Real.add_one_le_exp (-δ * Real.log (p : ℝ))]
          have h1 : 1 / (p : ℝ) - (1 / (p : ℝ)) * Real.exp (-δ * Real.log (p : ℝ)) ≤
              (1 / (p : ℝ)) * (δ * Real.log (p : ℝ)) := by nlinarith
          linarith [show (1 / (p : ℝ)) * (δ * Real.log (p : ℝ)) = δ * Real.log (p : ℝ) / (p : ℝ) by ring]
        calc (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)) -
              (-Real.log (1 - (p : ℝ) ^ (-s)) - (p : ℝ) ^ (-s))
            ≤ 2 * (1 / (p : ℝ)) * (1 / (p : ℝ) - (p : ℝ) ^ (-s)) := hnb.2
          _ ≤ 2 * (1 / (p : ℝ)) * (δ * Real.log (p : ℝ) / (p : ℝ)) := by gcongr
          _ = 2 * δ * (Real.log (p : ℝ) / (p : ℝ) ^ 2) := by ring
    _ = 2 * δ * ∑ p ∈ N.primesBelow, Real.log (p : ℝ) / (p : ℝ) ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ 2 * δ * C_sq := by
        rw [hC_sq]
        gcongr
        exact summable_log_div_sq.sum_le_tsum N.primesBelow fun n _ ↦ by
          rcases n with _ | n
          · simp
          · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 1))) (sq_nonneg _)
    _ = 2 * C_sq * δ := by ring

private lemma quad_up_sum_le
    {N M : ℕ} (hN_ge2 : 2 ≤ N) (hN_le_M : N ≤ M) {s : ℝ} (hs : 1 < s) :
    |∑ p ∈ M.primesBelow \ N.primesBelow, (-Real.log (1 - (p : ℝ) ^ (-s)) - (p : ℝ) ^ (-s))| ≤
      4 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h_nn : ∀ p ∈ M.primesBelow \ N.primesBelow, 0 ≤ -Real.log (1 - (p : ℝ) ^ (-s)) - (p : ℝ) ^ (-s) := by
    intro p hp
    have hp_prime := (Nat.mem_primesBelow.mp (Finset.sdiff_subset hp)).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have h1 : (p : ℝ) ^ (-s) ≤ 1 / 2 := by
      calc (p : ℝ) ^ (-s) ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = 1 / (p : ℝ) := by rw [Real.rpow_neg_one, one_div]
        _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have hnb := neg_log_one_sub_diff_bound le_rfl (Real.rpow_pos_of_pos (by linarith) _).le h1
    simpa using hnb.1
  rw [abs_of_nonneg (Finset.sum_nonneg h_nn)]
  calc ∑ p ∈ M.primesBelow \ N.primesBelow, (-Real.log (1 - (p : ℝ) ^ (-s)) - (p : ℝ) ^ (-s))
      ≤ ∑ p ∈ M.primesBelow \ N.primesBelow, 2 / (p : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp_prime := (Nat.mem_primesBelow.mp (Finset.sdiff_subset hp)).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have h_le_inv : (p : ℝ) ^ (-s) ≤ 1 / (p : ℝ) := by
          have h1 : (p : ℝ) ^ (-s) ≤ (p : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          rwa [Real.rpow_neg_one, ← one_div] at h1
        have h1 : (p : ℝ) ^ (-s) ≤ 1 / 2 :=
          h_le_inv.trans (one_div_le_one_div_of_le (by norm_num) hp2)
        have hnb := neg_log_one_sub_diff_bound le_rfl (Real.rpow_pos_of_pos hp_pos _).le h1
        simp only [sub_zero, Real.log_one, neg_zero] at hnb
        calc -Real.log (1 - (p : ℝ) ^ (-s)) - (p : ℝ) ^ (-s)
            ≤ 2 * ((p : ℝ) ^ (-s)) ^ 2 := by linarith [hnb.2]
          _ ≤ 2 * (1 / (p : ℝ)) ^ 2 := by gcongr
          _ = 2 / (p : ℝ) ^ 2 := by ring
    _ ≤ ∑ k ∈ Finset.Ico N M, 2 / (k : ℝ) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun _ _ _ ↦ by positivity)
        simp only [Finset.mem_sdiff, Nat.mem_primesBelow, Finset.mem_Ico] at hp ⊢
        refine ⟨?_, hp.1.1⟩
        by_contra hlt; exact hp.2 ⟨not_le.mp hlt, hp.1.2⟩
    _ ≤ ∑ k ∈ Finset.Ico N M, (2 / ((k - 1 : ℕ) : ℝ) - 2 / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        have hk2 : 2 ≤ k := by omega
        have hk2_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by omega)
        rw [hcast]
        have hdiff : 2 / ((k : ℝ) - 1) - 2 / (k : ℝ) = 2 / (((k : ℝ) - 1) * (k : ℝ)) := by
          field_simp [hk_pos.ne', show (k : ℝ) - 1 ≠ 0 by linarith]
          ring
        rw [hdiff]
        refine div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (by linarith) hk_pos) ?_
        nlinarith [hk2_real, hk_pos.le]
    _ = 2 / ((N - 1 : ℕ) : ℝ) - 2 / ((M - 1 : ℕ) : ℝ) := by
        have h_shift :
            ∑ k ∈ Finset.Ico N M, (2 / ((k - 1 : ℕ) : ℝ) - 2 / (k : ℝ)) =
              ∑ j ∈ Finset.Ico (N - 1) (M - 1), (2 / (j : ℝ) - 2 / ((j + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun k _ ↦ k - 1)
            (fun k hk ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hk; omega))
            (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
            (fun j hj ↦ ⟨j + 1, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega), by omega⟩)
            (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Nat.sub_add_cancel (by omega)])
        rw [h_shift]
        have htel : ∀ d : ℕ,
            ∑ j ∈ Finset.Ico (N - 1) ((N - 1) + d), (2 / (j : ℝ) - 2 / ((j + 1 : ℕ) : ℝ)) =
              2 / ((N - 1 : ℕ) : ℝ) - 2 / (((N - 1) + d : ℕ) : ℝ) := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
            ring
        have hM_eq : (N - 1) + (M - N) = M - 1 := by omega
        simpa [hM_eq] using htel (M - N)
    _ ≤ 4 / (N : ℝ) := by
        have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
        have hM1_nn : (0 : ℝ) ≤ 2 / ((M - 1 : ℕ) : ℝ) := by positivity
        have h_half : (N : ℝ) ≤ 2 * ((N - 1 : ℕ) : ℝ) := by
          have : N ≤ 2 * (N - 1) := by omega
          exact_mod_cast this
        have h_le : 2 / ((N - 1 : ℕ) : ℝ) ≤ 4 / (N : ℝ) := by
          rw [div_le_div_iff₀ hN1_pos hN_pos]
          linarith
        linarith

private lemma zero_tail_exp_bound {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le_half : δ ≤ 1 / 2) :
    |(∫ u in (δ * Real.log (2 : ℝ))..1, (1 - Real.exp (-u)) / u) -
        ∫ u in (0 : ℝ)..1, (1 - Real.exp (-u)) / u| ≤ δ := by
  have hδlog2_pos : 0 < δ * Real.log (2 : ℝ) := mul_pos hδ_pos (Real.log_pos (by norm_num))
  have hδlog2_le1 : δ * Real.log (2 : ℝ) ≤ 1 := by
    have : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hg_int_zero_one := intervalIntegrable_one_sub_exp_div_zero_one
  have h0_int : IntervalIntegrable (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) volume 0 (δ * Real.log (2 : ℝ)) :=
    hg_int_zero_one.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hδlog2_pos.le, hδlog2_le1⟩))
  have h1_int : IntervalIntegrable (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) volume (δ * Real.log (2 : ℝ)) 1 :=
    hg_int_zero_one.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hδlog2_pos.le, hδlog2_le1⟩) Set.right_mem_uIcc)
  have h_add := intervalIntegral.integral_add_adjacent_intervals h0_int h1_int
  have h_sub_eq :
      (∫ u in (δ * Real.log (2 : ℝ))..1, (1 - Real.exp (-u)) / u) -
          ∫ u in (0 : ℝ)..1, (1 - Real.exp (-u)) / u =
        - ∫ u in (0 : ℝ)..(δ * Real.log (2 : ℝ)), (1 - Real.exp (-u)) / u := by linarith
  rw [h_sub_eq, abs_neg]
  have h_nn : 0 ≤ ∫ u in (0 : ℝ)..(δ * Real.log (2 : ℝ)), (1 - Real.exp (-u)) / u :=
    intervalIntegral.integral_nonneg hδlog2_pos.le fun u hu ↦ by
      rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
      · simp
      · exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) hu_pos.le
  have h_ub : ∫ u in (0 : ℝ)..(δ * Real.log (2 : ℝ)), (1 - Real.exp (-u)) / u ≤ δ * Real.log (2 : ℝ) := by
    have hconst : ∫ u in (0 : ℝ)..(δ * Real.log (2 : ℝ)), (1 : ℝ) = δ * Real.log (2 : ℝ) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    conv_rhs => rw [← hconst]
    refine intervalIntegral.integral_mono_on hδlog2_pos.le h0_int
      (_root_.intervalIntegrable_const (c := (1 : ℝ)) (μ := volume)) fun u hu ↦ ?_
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · norm_num
    · have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      exact (div_le_one hu_pos).mpr (by linarith)
  rw [abs_of_nonneg h_nn]
  have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
  nlinarith

private lemma abel_low_exp_bound
    {N : ℕ} (hN_ge3 : 3 ≤ N) {C₁ δ s : ℝ} (hC₁_nn : 0 ≤ C₁)
    (hC₁ : ∀ t : ℝ, 2 ≤ t → |(∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLogDivCoeff k) - Real.log t| ≤ C₁)
    (hδ_pos : 0 < δ) (hδ_le_half : δ ≤ 1 / 2)
    (hδ_eq : δ = 1 / Real.log (N : ℝ)) (hs_eq : s = 1 + δ) :
    |(∑ p ∈ N.primesBelow, (1 / (p : ℝ) - (p : ℝ) ^ (-s))) -
        ∫ u in (0 : ℝ)..1, (1 - Real.exp (-u)) / u| ≤
      (2 * C₁ + 2) * δ + 1 / (N : ℝ) := by
  have hN_ge2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let f₁ : ℝ → ℝ := fun t ↦ (1 - Real.exp (-δ * Real.log t)) / Real.log t
  let f₁' : ℝ → ℝ := fun t ↦
    (δ * Real.log t * Real.exp (-δ * Real.log t) - (1 - Real.exp (-δ * Real.log t))) /
      (t * (Real.log t) ^ 2)
  have hf₁_deriv : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), HasDerivAt f₁ (f₁' t) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hu : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-δ * Real.log x))
        (δ * Real.exp (-δ * Real.log t) / t) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -δ * Real.log x) (-δ * t⁻¹) t :=
        (Real.hasDerivAt_log ht_pos.ne').const_mul (-δ)
      refine ((hasDerivAt_const t (1 : ℝ)).fun_sub h1.exp).congr_deriv ?_
      ring
    have hv : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
    refine (hu.div hv hlogt_pos.ne').congr_deriv ?_
    dsimp [f₁']
    field_simp [ht_pos.ne', hlogt_pos.ne']
  have hf₁'_cont : ContinuousOn f₁' (Set.Icc (2 : ℝ) (N : ℝ)) := by
    refine ContinuousOn.div ?_ ?_ fun t ht ↦ ?_
    · have hlog_cont : ContinuousOn Real.log (Set.Icc (2 : ℝ) (N : ℝ)) :=
        Real.continuousOn_log.mono fun t ht ↦ (by linarith [ht.1] : t ≠ 0)
      have hexp_cont : ContinuousOn (fun t : ℝ ↦ Real.exp (-δ * Real.log t)) (Set.Icc (2 : ℝ) (N : ℝ)) :=
        Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hlog_cont)
      exact ((continuousOn_const.mul hlog_cont).mul hexp_cont).sub (continuousOn_const.sub hexp_cont)
    · exact continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht ↦ (by linarith [ht.1] : t ≠ 0)).pow 2)
    · have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      exact mul_ne_zero (by linarith [ht.1]) (pow_ne_zero 2 hlogt_pos.ne')
  have hf₁_nn : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), 0 ≤ f₁ t := by
    intro t ht
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hexp_le : Real.exp (-δ * Real.log t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hδ_pos, hlogt_pos])
    exact div_nonneg (sub_nonneg.mpr hexp_le) hlogt_pos.le
  have hf₁'_nonpos : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ), f₁' t ≤ 0 := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have h_exp : 1 + δ * Real.log t ≤ Real.exp (δ * Real.log t) :=
      by linarith [Real.add_one_le_exp (δ * Real.log t)]
    have h_mul : (1 + δ * Real.log t) * Real.exp (-δ * Real.log t) ≤ 1 := by
      rw [show -δ * Real.log t = -(δ * Real.log t) by ring, Real.exp_neg]
      exact mul_inv_le_one_of_le₀ h_exp (Real.exp_pos _).le
    have h_num : δ * Real.log t * Real.exp (-δ * Real.log t) - (1 - Real.exp (-δ * Real.log t)) ≤ 0 := by
      linarith
    exact div_nonpos_of_nonpos_of_nonneg h_num (mul_nonneg ht_pos.le (sq_nonneg _))
  have h_abel_low := abs_sum_Ioc_mul_primeLogDivCoeff_sub_integral_le
    (le_refl 2) hN_ge2 hC₁_nn hC₁ hf₁_deriv hf₁'_cont hf₁_nn hf₁'_nonpos
  have hf₁_at2 : f₁ (2 : ℝ) ≤ δ := by
    dsimp [f₁]
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have h1 : 1 - Real.exp (-δ * Real.log (2 : ℝ)) ≤ δ * Real.log (2 : ℝ) := by
      linarith [Real.add_one_le_exp (-δ * Real.log (2 : ℝ))]
    calc (1 - Real.exp (-δ * Real.log (2 : ℝ))) / Real.log (2 : ℝ)
        ≤ (δ * Real.log (2 : ℝ)) / Real.log (2 : ℝ) := by gcongr
      _ = δ := by field_simp [hlog2_pos.ne']
  have h_comp_low :
      ∫ t in (2 : ℝ)..(N : ℝ), f₁ t / t =
        ∫ u in (δ * Real.log (2 : ℝ))..1, (1 - Real.exp (-u)) / u := by
    have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
    have hφ_deriv : ∀ t ∈ Set.uIcc (2 : ℝ) (N : ℝ), HasDerivAt (fun x : ℝ ↦ δ * Real.log x) (δ / t) t := by
      intro t ht
      rw [Set.uIcc_of_le h2N] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      exact ((Real.hasDerivAt_log ht_pos.ne').const_mul δ).congr_deriv (by ring)
    have hφ'_cont : ContinuousOn (fun t : ℝ ↦ δ / t) (Set.uIcc (2 : ℝ) (N : ℝ)) := by
      rw [Set.uIcc_of_le h2N]
      exact continuousOn_const.div continuousOn_id fun t ht ↦
        (ne_of_gt (by linarith [ht.1] : (0 : ℝ) < t) : id t ≠ 0)
    have hg_cont : ContinuousOn (fun u : ℝ ↦ (1 - Real.exp (-u)) / u)
        ((fun x : ℝ ↦ δ * Real.log x) '' Set.uIcc (2 : ℝ) (N : ℝ)) := by
      refine (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn).div
        continuousOn_id fun u hu ↦ ?_
      rcases hu with ⟨t, ht, rfl⟩
      rw [Set.uIcc_of_le h2N] at ht
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      exact (mul_pos hδ_pos hlogt_pos).ne'
    have hsub := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hg_cont
    have hφ_N : δ * Real.log (N : ℝ) = 1 := by rw [hδ_eq]; field_simp [hlogN_pos.ne']
    rw [hφ_N] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le h2N] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    dsimp [f₁, Function.comp_apply]
    field_simp [hδ_pos.ne', hlogt_pos.ne', ht_pos.ne']
  have h_end_low :
      |(∑ p ∈ N.primesBelow, (1 / (p : ℝ) - (p : ℝ) ^ (-s))) -
          (∑ k ∈ Finset.Ioc 2 N, f₁ (k : ℝ) * primeLogDivCoeff k)| ≤ δ + 1 / (N : ℝ) := by
    have h_term_eq : ∀ k : ℕ, 2 ≤ k →
        f₁ (k : ℝ) * primeLogDivCoeff k = if k.Prime then 1 / (k : ℝ) - (k : ℝ) ^ (-s) else 0 := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have h_ks : (k : ℝ) ^ (-s) = (1 / (k : ℝ)) * Real.exp (-δ * Real.log (k : ℝ)) := by
        rw [Real.rpow_def_of_pos hk_pos,
          show Real.log (k : ℝ) * (-s) = -Real.log (k : ℝ) + -δ * Real.log (k : ℝ) by
            rw [hs_eq]; ring,
          Real.exp_add, Real.exp_neg, Real.exp_log hk_pos, one_div]
      dsimp [f₁, primeLogDivCoeff]
      split_ifs
      · rw [h_ks]
        field_simp [hlogk_pos.ne', hk_pos.ne']
      · ring
    have h_Ioc_eq :
        ∑ k ∈ Finset.Ioc 2 N, f₁ (k : ℝ) * primeLogDivCoeff k =
          ∑ p ∈ (Finset.Ioc 2 N).filter Nat.Prime, (1 / (p : ℝ) - (p : ℝ) ^ (-s)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact h_term_eq k (by rw [Finset.mem_Ioc] at hk; omega)
    have h_primes_eq :
        N.primesBelow = insert 2 ((Finset.Ioc 2 N).filter Nat.Prime \ (if N.Prime then {N} else ∅)) := by
      ext p
      simp only [Nat.mem_primesBelow, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_Ioc]
      split_ifs with hNp
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨hpN, hp⟩
          rcases eq_or_lt_of_le hp.two_le with rfl | hp2
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨⟨hp2, hpN.le⟩, hp⟩, hpN.ne⟩
        · rintro (rfl | ⟨⟨⟨_, hpN⟩, hp⟩, hne⟩)
          · exact ⟨by omega, Nat.prime_two⟩
          · exact ⟨lt_of_le_of_ne hpN hne, hp⟩
      · simp only [Finset.notMem_empty, not_false_eq_true, and_true]
        constructor
        · rintro ⟨hpN, hp⟩
          rcases eq_or_lt_of_le hp.two_le with rfl | hp2
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨hp2, hpN.le⟩, hp⟩
        · rintro (rfl | ⟨⟨_, hpN⟩, hp⟩)
          · exact ⟨by omega, Nat.prime_two⟩
          · refine ⟨lt_of_le_of_ne hpN ?_, hp⟩
            rintro rfl; exact hNp hp
    have h_diff_eq :
        (∑ p ∈ N.primesBelow, (1 / (p : ℝ) - (p : ℝ) ^ (-s))) -
            (∑ k ∈ Finset.Ioc 2 N, f₁ (k : ℝ) * primeLogDivCoeff k) =
          (1 / (2 : ℝ) - (2 : ℝ) ^ (-s)) -
            (if N.Prime then 1 / (N : ℝ) - (N : ℝ) ^ (-s) else 0) := by
      rw [h_Ioc_eq, h_primes_eq, Finset.sum_insert (by simp)]
      split_ifs with hNp
      · have hN_mem : N ∈ (Finset.Ioc 2 N).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩, hNp⟩
        rw [Finset.sum_sdiff_eq_sub (Finset.singleton_subset_iff.mpr hN_mem), Finset.sum_singleton]
        ring
      · simp
    rw [h_diff_eq]
    have h2_bound : 0 ≤ 1 / (2 : ℝ) - (2 : ℝ) ^ (-s) ∧ 1 / (2 : ℝ) - (2 : ℝ) ^ (-s) ≤ δ := by
      have h_2s : (2 : ℝ) ^ (-s) = (1 / (2 : ℝ)) * Real.exp (-δ * Real.log (2 : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num),
          show Real.log 2 * (-s) = -Real.log 2 + -δ * Real.log 2 by rw [hs_eq]; ring,
          Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num), one_div]
      rw [h_2s]
      have hexp_le : Real.exp (-δ * Real.log (2 : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
      have hexp_lb : 1 - δ * Real.log (2 : ℝ) ≤ Real.exp (-δ * Real.log (2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-δ * Real.log (2 : ℝ))]
      have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
      constructor <;> nlinarith
    have hN_bound : 0 ≤ (if N.Prime then 1 / (N : ℝ) - (N : ℝ) ^ (-s) else 0) ∧
        (if N.Prime then 1 / (N : ℝ) - (N : ℝ) ^ (-s) else 0) ≤ 1 / (N : ℝ) := by
      split_ifs
      · have h1 : (N : ℝ) ^ (-s) ≤ 1 / (N : ℝ) := by
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
          have h := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : -s ≤ -1)
          rwa [Real.rpow_neg_one, ← one_div] at h
        have h2 : 0 ≤ (N : ℝ) ^ (-s) := (Real.rpow_pos_of_pos hN_pos _).le
        constructor <;> linarith
      · exact ⟨le_rfl, by positivity⟩
    rw [abs_le]
    constructor <;> linarith
  have h_zero_tail := zero_tail_exp_bound hδ_pos hδ_le_half
  have h_abel_low' :
      |(∑ k ∈ Finset.Ioc 2 N, f₁ (k : ℝ) * primeLogDivCoeff k) -
          ∫ t in (2 : ℝ)..(N : ℝ), f₁ t / t| ≤ 2 * C₁ * δ := by
    calc |(∑ k ∈ Finset.Ioc 2 N, f₁ (k : ℝ) * primeLogDivCoeff k) -
            ∫ t in (2 : ℝ)..(N : ℝ), f₁ t / t|
        ≤ 2 * C₁ * f₁ (2 : ℝ) := h_abel_low
      _ ≤ 2 * C₁ * δ := by gcongr
  have h_split :
      (∑ p ∈ N.primesBelow, (1 / (p : ℝ) - (p : ℝ) ^ (-s))) -
          ∫ u in (0 : ℝ)..1, (1 - Real.exp (-u)) / u =
        ((∑ p ∈ N.primesBelow, (1 / (p : ℝ) - (p : ℝ) ^ (-s))) -
          (∑ k ∈ Finset.Ioc 2 N, f₁ (k : ℝ) * primeLogDivCoeff k)) +
        ((∑ k ∈ Finset.Ioc 2 N, f₁ (k : ℝ) * primeLogDivCoeff k) -
          ∫ t in (2 : ℝ)..(N : ℝ), f₁ t / t) +
        ((∫ u in (δ * Real.log (2 : ℝ))..1, (1 - Real.exp (-u)) / u) -
          ∫ u in (0 : ℝ)..1, (1 - Real.exp (-u)) / u) := by
    rw [h_comp_low]; ring
  rw [h_split]
  have h1 := abs_add_le
    (((∑ p ∈ N.primesBelow, (1 / (p : ℝ) - (p : ℝ) ^ (-s))) -
      (∑ k ∈ Finset.Ioc 2 N, f₁ (k : ℝ) * primeLogDivCoeff k)) +
    ((∑ k ∈ Finset.Ioc 2 N, f₁ (k : ℝ) * primeLogDivCoeff k) -
      ∫ t in (2 : ℝ)..(N : ℝ), f₁ t / t))
    ((∫ u in (δ * Real.log (2 : ℝ))..1, (1 - Real.exp (-u)) / u) -
      ∫ u in (0 : ℝ)..1, (1 - Real.exp (-u)) / u)
  have h2 := abs_add_le
    ((∑ p ∈ N.primesBelow, (1 / (p : ℝ) - (p : ℝ) ^ (-s))) -
      (∑ k ∈ Finset.Ioc 2 N, f₁ (k : ℝ) * primeLogDivCoeff k))
    ((∑ k ∈ Finset.Ioc 2 N, f₁ (k : ℝ) * primeLogDivCoeff k) -
      ∫ t in (2 : ℝ)..(N : ℝ), f₁ t / t)
  linarith

private lemma abel_up_exp_bound
    {N M : ℕ} (hN_ge2 : 2 ≤ N) (hN_lt_M : N < M) {C₁ δ s : ℝ} (hC₁_nn : 0 ≤ C₁)
    (hC₁ : ∀ t : ℝ, 2 ≤ t → |(∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLogDivCoeff k) - Real.log t| ≤ C₁)
    (hδ_pos : 0 < δ) (hδ_eq : δ = 1 / Real.log (N : ℝ)) (hs_eq : s = 1 + δ) :
    |(∑ p ∈ M.primesBelow \ N.primesBelow, (p : ℝ) ^ (-s)) -
        ∫ u in (1 : ℝ)..(δ * Real.log (M : ℝ)), Real.exp (-u) / u| ≤
      2 * C₁ * δ + 1 / (N : ℝ) := by
  have hN_le_M : N ≤ M := hN_lt_M.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let f₂ : ℝ → ℝ := fun t ↦ Real.exp (-δ * Real.log t) / Real.log t
  let f₂' : ℝ → ℝ := fun t ↦
    -(δ * Real.log t + 1) * Real.exp (-δ * Real.log t) / (t * (Real.log t) ^ 2)
  have hf₂_deriv : ∀ t ∈ Set.Icc (N : ℝ) (M : ℝ), HasDerivAt f₂ (f₂' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hN_pos ht.1
    have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le hlogN_pos (Real.log_le_log hN_pos ht.1)
    have hu : HasDerivAt (fun x : ℝ ↦ Real.exp (-δ * Real.log x))
        (-δ * Real.exp (-δ * Real.log t) / t) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -δ * Real.log x) (-δ * t⁻¹) t :=
        (Real.hasDerivAt_log ht_pos.ne').const_mul (-δ)
      refine h1.exp.congr_deriv ?_
      ring
    have hv : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
    refine (hu.div hv hlogt_pos.ne').congr_deriv ?_
    dsimp [f₂']
    field_simp [ht_pos.ne', hlogt_pos.ne']
    ring
  have hf₂'_cont : ContinuousOn f₂' (Set.Icc (N : ℝ) (M : ℝ)) := by
    have hlog_cont : ContinuousOn Real.log (Set.Icc (N : ℝ) (M : ℝ)) :=
      Real.continuousOn_log.mono fun t ht ↦ (lt_of_lt_of_le hN_pos ht.1).ne'
    have hexp_cont : ContinuousOn (fun t : ℝ ↦ Real.exp (-δ * Real.log t)) (Set.Icc (N : ℝ) (M : ℝ)) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hlog_cont)
    refine ContinuousOn.div
      (((continuousOn_const.mul hlog_cont).add continuousOn_const).neg.mul hexp_cont)
      (continuousOn_id.mul (hlog_cont.pow 2)) fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le hN_pos ht.1
    have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le hlogN_pos (Real.log_le_log hN_pos ht.1)
    exact mul_ne_zero ht_pos.ne' (pow_ne_zero 2 hlogt_pos.ne')
  have hf₂_nn : ∀ t ∈ Set.Icc (N : ℝ) (M : ℝ), 0 ≤ f₂ t := by
    intro t ht
    have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le hlogN_pos (Real.log_le_log hN_pos ht.1)
    exact div_nonneg (Real.exp_pos _).le hlogt_pos.le
  have hf₂'_nonpos : ∀ t ∈ Set.Icc (N : ℝ) (M : ℝ), f₂' t ≤ 0 := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hN_pos ht.1
    have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le hlogN_pos (Real.log_le_log hN_pos ht.1)
    dsimp [f₂']
    refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_nonneg ht_pos.le (sq_nonneg _))
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [mul_pos hδ_pos hlogt_pos]) (Real.exp_pos _).le
  have h_abel_up := abs_sum_Ioc_mul_primeLogDivCoeff_sub_integral_le
    hN_ge2 hN_le_M hC₁_nn hC₁ hf₂_deriv hf₂'_cont hf₂_nn hf₂'_nonpos
  have hf₂_atN : f₂ (N : ℝ) ≤ δ := by
    dsimp [f₂]
    have h1 : Real.exp (-δ * Real.log (N : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hδ_pos, hlogN_pos])
    calc Real.exp (-δ * Real.log (N : ℝ)) / Real.log (N : ℝ)
        ≤ 1 / Real.log (N : ℝ) := div_le_div_of_nonneg_right h1 hlogN_pos.le
      _ = δ := hδ_eq.symm
  have h_comp_up :
      ∫ t in (N : ℝ)..(M : ℝ), f₂ t / t =
        ∫ u in (1 : ℝ)..(δ * Real.log (M : ℝ)), Real.exp (-u) / u := by
    have hNM : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hN_le_M
    have hφ_deriv : ∀ t ∈ Set.uIcc (N : ℝ) (M : ℝ), HasDerivAt (fun x : ℝ ↦ δ * Real.log x) (δ / t) t := by
      intro t ht
      rw [Set.uIcc_of_le hNM] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hN_pos ht.1
      exact ((Real.hasDerivAt_log ht_pos.ne').const_mul δ).congr_deriv (by ring)
    have hφ'_cont : ContinuousOn (fun t : ℝ ↦ δ / t) (Set.uIcc (N : ℝ) (M : ℝ)) := by
      rw [Set.uIcc_of_le hNM]
      exact continuousOn_const.div continuousOn_id fun t ht ↦ (lt_of_lt_of_le hN_pos ht.1).ne'
    have hg_cont : ContinuousOn (fun u : ℝ ↦ Real.exp (-u) / u)
        ((fun x : ℝ ↦ δ * Real.log x) '' Set.uIcc (N : ℝ) (M : ℝ)) := by
      refine (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id fun u hu ↦ ?_
      rcases hu with ⟨t, ht, rfl⟩
      rw [Set.uIcc_of_le hNM] at ht
      have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le hlogN_pos (Real.log_le_log hN_pos ht.1)
      exact (mul_pos hδ_pos hlogt_pos).ne'
    have hsub := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hg_cont
    have hφ_N : δ * Real.log (N : ℝ) = 1 := by rw [hδ_eq]; field_simp [hlogN_pos.ne']
    rw [hφ_N] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hNM] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hN_pos ht.1
    have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le hlogN_pos (Real.log_le_log hN_pos ht.1)
    dsimp [f₂, Function.comp_apply]
    field_simp [hδ_pos.ne', hlogt_pos.ne', ht_pos.ne']
  have h_end_up :
      |(∑ p ∈ M.primesBelow \ N.primesBelow, (p : ℝ) ^ (-s)) -
          (∑ k ∈ Finset.Ioc N M, f₂ (k : ℝ) * primeLogDivCoeff k)| ≤ 1 / (N : ℝ) := by
    have h_term_eq : ∀ k : ℕ, 2 ≤ k →
        f₂ (k : ℝ) * primeLogDivCoeff k = if k.Prime then (k : ℝ) ^ (-s) else 0 := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have h_ks : (k : ℝ) ^ (-s) = (1 / (k : ℝ)) * Real.exp (-δ * Real.log (k : ℝ)) := by
        rw [Real.rpow_def_of_pos hk_pos,
          show Real.log (k : ℝ) * (-s) = -Real.log (k : ℝ) + -δ * Real.log (k : ℝ) by
            rw [hs_eq]; ring,
          Real.exp_add, Real.exp_neg, Real.exp_log hk_pos, one_div]
      dsimp [f₂, primeLogDivCoeff]
      split_ifs
      · rw [h_ks]
        field_simp [hlogk_pos.ne', hk_pos.ne']
      · ring
    have h_Ioc_eq :
        ∑ k ∈ Finset.Ioc N M, f₂ (k : ℝ) * primeLogDivCoeff k =
          ∑ p ∈ (Finset.Ioc N M).filter Nat.Prime, (p : ℝ) ^ (-s) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact h_term_eq k (by rw [Finset.mem_Ioc] at hk; omega)
    have h_sdiff_eq :
        M.primesBelow \ N.primesBelow =
          (Finset.Ioc N M).filter Nat.Prime \ (if M.Prime then {M} else ∅) ∪
            (if N.Prime then {N} else ∅) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc,
        Nat.mem_primesBelow]
      by_cases hMp : M.Prime <;> by_cases hNp : N.Prime <;>
        simp only [hMp, hNp, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty,
          not_false_eq_true, and_true, or_false]
      · constructor
        · rintro ⟨⟨hpM, hp⟩, hnp⟩
          have hpN : N ≤ p := by by_contra hlt; exact hnp ⟨not_le.mp hlt, hp⟩
          rcases eq_or_lt_of_le hpN with rfl | hgt
          · exact Or.inr rfl
          · exact Or.inl ⟨⟨⟨hgt, hpM.le⟩, hp⟩, hpM.ne⟩
        · rintro (⟨⟨⟨hgt, hpM⟩, hp⟩, hne⟩ | rfl)
          · exact ⟨⟨lt_of_le_of_ne hpM hne, hp⟩, fun h ↦ absurd h.1 (not_lt.mpr hgt.le)⟩
          · exact ⟨⟨hN_lt_M, hNp⟩, fun h ↦ h.1.false⟩
      · constructor
        · rintro ⟨⟨hpM, hp⟩, hnp⟩
          have hpN : N ≤ p := by by_contra hlt; exact hnp ⟨not_le.mp hlt, hp⟩
          refine ⟨⟨⟨?_, hpM.le⟩, hp⟩, hpM.ne⟩
          by_contra hle
          have hp_eq : p = N := by omega
          exact hNp (hp_eq ▸ hp)
        · rintro ⟨⟨⟨hgt, hpM⟩, hp⟩, hne⟩
          exact ⟨⟨lt_of_le_of_ne hpM hne, hp⟩, fun h ↦ absurd h.1 (not_lt.mpr hgt.le)⟩
      · constructor
        · rintro ⟨⟨hpM, hp⟩, hnp⟩
          have hpN : N ≤ p := by by_contra hlt; exact hnp ⟨not_le.mp hlt, hp⟩
          rcases eq_or_lt_of_le hpN with rfl | hgt
          · exact Or.inr rfl
          · exact Or.inl ⟨⟨hgt, hpM.le⟩, hp⟩
        · rintro (⟨⟨hgt, hpM⟩, hp⟩ | rfl)
          · refine ⟨⟨lt_of_le_of_ne hpM ?_, hp⟩, fun h ↦ absurd h.1 (not_lt.mpr hgt.le)⟩
            rintro rfl; exact hMp hp
          · exact ⟨⟨hN_lt_M, hNp⟩, fun h ↦ h.1.false⟩
      · constructor
        · rintro ⟨⟨hpM, hp⟩, hnp⟩
          have hpN : N ≤ p := by by_contra hlt; exact hnp ⟨not_le.mp hlt, hp⟩
          refine ⟨⟨?_, hpM.le⟩, hp⟩
          by_contra hle
          have hp_eq : p = N := by omega
          exact hNp (hp_eq ▸ hp)
        · rintro ⟨⟨hgt, hpM⟩, hp⟩
          refine ⟨⟨lt_of_le_of_ne hpM ?_, hp⟩, fun h ↦ absurd h.1 (not_lt.mpr hgt.le)⟩
          rintro rfl; exact hMp hp
    have h_diff_eq :
        (∑ p ∈ M.primesBelow \ N.primesBelow, (p : ℝ) ^ (-s)) -
            (∑ k ∈ Finset.Ioc N M, f₂ (k : ℝ) * primeLogDivCoeff k) =
          (if N.Prime then (N : ℝ) ^ (-s) else 0) -
            (if M.Prime then (M : ℝ) ^ (-s) else 0) := by
      rw [h_Ioc_eq, h_sdiff_eq, Finset.sum_union]
      · have hM_sum :
            ∑ p ∈ (Finset.Ioc N M).filter Nat.Prime \ (if M.Prime then {M} else ∅), (p : ℝ) ^ (-s) =
              (∑ p ∈ (Finset.Ioc N M).filter Nat.Prime, (p : ℝ) ^ (-s)) -
                (if M.Prime then (M : ℝ) ^ (-s) else 0) := by
          split_ifs with hMp
          · have hM_mem : M ∈ (Finset.Ioc N M).filter Nat.Prime :=
              Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hN_lt_M, le_rfl⟩, hMp⟩
            rw [Finset.sum_sdiff_eq_sub (Finset.singleton_subset_iff.mpr hM_mem), Finset.sum_singleton]
          · simp
        have hN_sum :
            ∑ p ∈ (if N.Prime then ({N} : Finset ℕ) else ∅), (p : ℝ) ^ (-s) =
              if N.Prime then (N : ℝ) ^ (-s) else 0 := by split_ifs <;> simp
        rw [hM_sum, hN_sum]
        ring
      · rw [Finset.disjoint_left]
        intro p hp1 hp2
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc] at hp1
        split_ifs at hp2 <;> simp at hp2
        · subst hp2; omega
    rw [h_diff_eq]
    have hN_bnd : 0 ≤ (if N.Prime then (N : ℝ) ^ (-s) else 0) ∧
        (if N.Prime then (N : ℝ) ^ (-s) else 0) ≤ 1 / (N : ℝ) := by
      split_ifs
      · refine ⟨(Real.rpow_pos_of_pos hN_pos _).le, ?_⟩
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        have h := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : -s ≤ -1)
        rwa [Real.rpow_neg_one, ← one_div] at h
      · exact ⟨le_rfl, by positivity⟩
    have hM_bnd : 0 ≤ (if M.Prime then (M : ℝ) ^ (-s) else 0) ∧
        (if M.Prime then (M : ℝ) ^ (-s) else 0) ≤ 1 / (N : ℝ) := by
      split_ifs
      · have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
        refine ⟨(Real.rpow_pos_of_pos hM_pos _).le, ?_⟩
        have h := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith : -s ≤ -1)
        rw [Real.rpow_neg_one, ← one_div] at h
        exact h.trans (one_div_le_one_div_of_le hN_pos (by exact_mod_cast hN_le_M))
      · exact ⟨le_rfl, by positivity⟩
    rw [abs_le]
    constructor <;> linarith
  have h_abel_up' :
      |(∑ k ∈ Finset.Ioc N M, f₂ (k : ℝ) * primeLogDivCoeff k) -
          ∫ t in (N : ℝ)..(M : ℝ), f₂ t / t| ≤ 2 * C₁ * δ := by
    calc |(∑ k ∈ Finset.Ioc N M, f₂ (k : ℝ) * primeLogDivCoeff k) -
            ∫ t in (N : ℝ)..(M : ℝ), f₂ t / t|
        ≤ 2 * C₁ * f₂ (N : ℝ) := h_abel_up
      _ ≤ 2 * C₁ * δ := by gcongr
  have h_split :
      (∑ p ∈ M.primesBelow \ N.primesBelow, (p : ℝ) ^ (-s)) -
          ∫ u in (1 : ℝ)..(δ * Real.log (M : ℝ)), Real.exp (-u) / u =
        ((∑ p ∈ M.primesBelow \ N.primesBelow, (p : ℝ) ^ (-s)) -
          (∑ k ∈ Finset.Ioc N M, f₂ (k : ℝ) * primeLogDivCoeff k)) +
        ((∑ k ∈ Finset.Ioc N M, f₂ (k : ℝ) * primeLogDivCoeff k) -
          ∫ t in (N : ℝ)..(M : ℝ), f₂ t / t) := by
    rw [h_comp_up]; ring
  rw [h_split]
  exact (abs_add_le _ _).trans (by linarith [h_end_up, h_abel_up'])

/-- **A2_01a.3 (Mertens' Third Theorem)**:
`(log N) * ∏_{p < N} (1 - 1 / p) → e^{-γ}` as `N → ∞`. -/
theorem tendsto_log_mul_prod_one_sub_inv_prime :
    Filter.Tendsto
      (fun N : ℕ ↦ Real.log (N : ℝ) * ∏ p ∈ N.primesBelow, (1 - 1 / (p : ℝ)))
      Filter.atTop (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
  suffices hlog_tend :
      Tendsto (fun N : ℕ ↦
          Real.log (Real.log (N : ℝ) * ∏ p ∈ N.primesBelow, (1 - 1 / (p : ℝ))))
        atTop (nhds (-Real.eulerMascheroniConstant)) by
    have h_exp := (Real.continuous_exp.tendsto (-Real.eulerMascheroniConstant)).comp hlog_tend
    refine h_exp.congr' (Filter.eventually_atTop.mpr ⟨3, fun N hN ↦ ?_⟩)
    have hN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hprod_pos : 0 < ∏ p ∈ N.primesBelow, (1 - 1 / (p : ℝ)) := by
      refine Finset.prod_pos fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    exact Real.exp_log (mul_pos hN_pos hprod_pos)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_sum_Icc_primeLogDivCoeff_sub_log_le
  have hC₁_nn : 0 ≤ C₁ := hC₁_pos.le
  obtain ⟨C_sq, hC_sq_eq⟩ : ∃ C_sq : ℝ, C_sq = ∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ 2 :=
    ⟨_, rfl⟩
  have hC_sq_nn : 0 ≤ C_sq := by
    rw [hC_sq_eq]
    exact tsum_nonneg fun n ↦ by
      rcases n with _ | n
      · simp
      · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 1))) (sq_nonneg _)
  obtain ⟨K_err, hK_err_eq⟩ : ∃ K_err : ℝ, K_err = 1 + 2 * C_sq + 4 * C₁ + 5 := ⟨_, rfl⟩
  have hK_err_pos : 0 < K_err := by rw [hK_err_eq]; linarith
  have hlog_atTop : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hlog_atTop.eventually_ge_atTop (max 2 (4 * K_err / ε + 1)))
  let N₀ : ℕ := max N₁ (Nat.ceil (24 / ε) + 9)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN_ge_N₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge9 : 9 ≤ N := by
    have : Nat.ceil (24 / ε) + 9 ≤ N := le_trans (le_max_right _ _) hN
    omega
  have hN_ge2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_ge : max 2 (4 * K_err / ε + 1) ≤ Real.log (N : ℝ) := hN₁ N hN_ge_N₁
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hlogN_ge
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlog_logN_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos (by linarith)
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ, δ = 1 / Real.log (N : ℝ) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    rw [hδ_eq, div_le_iff₀ hlogN_pos]; linarith
  have hK_err_δ : K_err * δ < ε / 4 := by
    have h1 : 4 * K_err / ε < Real.log (N : ℝ) :=
      lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hlogN_ge)
    have h2 : 4 * K_err < ε * Real.log (N : ℝ) := by
      have := (div_lt_iff₀ hε).mp h1
      linarith
    rw [hδ_eq, mul_one_div, div_lt_iff₀ hlogN_pos]
    linarith
  have h_invN : 6 / (N : ℝ) < ε / 4 := by
    have h1 : 24 / ε < (N : ℝ) := by
      have hc : 24 / ε ≤ (Nat.ceil (24 / ε) : ℝ) := Nat.le_ceil _
      have hnat : Nat.ceil (24 / ε) + 9 ≤ N := le_trans (le_max_right _ _) hN
      have hnat' : (Nat.ceil (24 / ε) : ℝ) + 9 ≤ (N : ℝ) := by exact_mod_cast hnat
      linarith
    have h2 : 24 < ε * (N : ℝ) := by
      have := (div_lt_iff₀ hε).mp h1
      linarith
    rw [div_lt_iff₀ hN_pos]
    linarith
  obtain ⟨s, hs_eq⟩ : ∃ s : ℝ, s = 1 + δ := ⟨_, rfl⟩
  have hs_gt1 : 1 < s := by rw [hs_eq]; linarith
  have hs_sub : s - 1 = δ := by rw [hs_eq]; ring
  have hinv_s_sub : 1 / (s - 1) = Real.log (N : ℝ) := by
    rw [hs_sub, hδ_eq, one_div_one_div]
  let g_mon : ℕ →* ℝ :=
    { toFun := fun n ↦ (n : ℝ) ^ (-s)
      map_one' := by simp
      map_mul' := fun m n ↦ by
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)] }
  have hg_sum : Summable (g_mon : ℕ → ℝ) := Real.summable_nat_rpow.mpr (by linarith)
  have hg_zero : g_mon 0 = 0 := Real.zero_rpow (by linarith)
  have hZ_bounds := tsum_nat_rpow_neg_bounds hs_gt1
  rw [hinv_s_sub] at hZ_bounds
  obtain ⟨Z, hZ_eq⟩ : ∃ Z : ℝ, Z = ∑' n : ℕ, g_mon n := ⟨_, rfl⟩
  have hZ_ge : Real.log (N : ℝ) ≤ Z := hZ_eq ▸ hZ_bounds.1
  have hZ_le : Z ≤ 1 + Real.log (N : ℝ) := hZ_eq ▸ hZ_bounds.2
  have hZ_pos : 0 < Z := lt_of_lt_of_le hlogN_pos hZ_ge
  -- Term 1: |log(log N) - log Z| ≤ δ
  have h_term1 : |Real.log (Real.log (N : ℝ)) - Real.log Z| ≤ δ := by
    have h0 : 0 ≤ Real.log Z - Real.log (Real.log (N : ℝ)) :=
      sub_nonneg.mpr (Real.log_le_log hlogN_pos hZ_ge)
    have hdiv : Real.log Z - Real.log (Real.log (N : ℝ)) = Real.log (Z / Real.log (N : ℝ)) :=
      (Real.log_div hZ_pos.ne' hlogN_pos.ne').symm
    have h_ub : Z / Real.log (N : ℝ) ≤ 1 + δ := by
      rw [hδ_eq, div_le_iff₀ hlogN_pos]
      calc Z ≤ 1 + Real.log (N : ℝ) := hZ_le
        _ = (1 + 1 / Real.log (N : ℝ)) * Real.log (N : ℝ) := by field_simp [hlogN_pos.ne']; ring
    have h_le : Real.log (Z / Real.log (N : ℝ)) ≤ δ := by
      have := Real.log_le_sub_one_of_pos (div_pos hZ_pos hlogN_pos)
      linarith
    rw [abs_sub_comm, abs_of_nonneg h0, hdiv]
    exact h_le
  -- Choose M ≥ N + 1 large enough for smoothNumbers approximation and upper integral tail
  have h_log_smooth_tend :
      Tendsto (fun M : ℕ ↦ Real.log (∑' m : M.smoothNumbers, g_mon m)) atTop (𝓝 (Real.log Z)) := by
    have h_smooth_tend :
        Tendsto (fun M : ℕ ↦ ∑' m : M.smoothNumbers, g_mon m) atTop (𝓝 Z) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨M₁, hM₁⟩ := EulerProduct.norm_tsum_smoothNumbers_sub_tsum_lt hg_sum hg_zero hη
      refine ⟨M₁, fun M hM ↦ ?_⟩
      rw [Real.dist_eq, abs_sub_comm, hZ_eq]
      exact hM₁ M hM
    exact (Real.continuousAt_log hZ_pos.ne').tendsto.comp h_smooth_tend
  have h_upper_int_tend :
      Tendsto (fun M : ℕ ↦ ∫ u in (1 : ℝ)..(δ * Real.log (M : ℝ)), Real.exp (-u) / u)
        atTop (𝓝 (∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) / u)) := by
    have h_int_tend := intervalIntegral_tendsto_integral_Ioi 1 integrableOn_exp_div_Ioi_one tendsto_id
    have h_arg_tend : Tendsto (fun M : ℕ ↦ δ * Real.log (M : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hδ_pos hlog_atTop
    exact h_int_tend.comp h_arg_tend
  rw [Metric.tendsto_atTop] at h_log_smooth_tend h_upper_int_tend
  obtain ⟨M₁, hM₁⟩ := h_log_smooth_tend (ε / 8) (by linarith)
  obtain ⟨M₂, hM₂⟩ := h_upper_int_tend (ε / 8) (by linarith)
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, M = max (N + 1) (max M₁ M₂) := ⟨_, rfl⟩
  have hM_gt_N : N + 1 ≤ M := hM_eq ▸ le_max_left _ _
  have hN_le_M : N ≤ M := by omega
  have hM_ge_M₁ : M₁ ≤ M := hM_eq ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have hM_ge_M₂ : M₂ ≤ M := hM_eq ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have h_term_smooth :
      |Real.log Z - Real.log (∑' m : M.smoothNumbers, g_mon m)| < ε / 8 := by
    rw [abs_sub_comm]; exact hM₁ M hM_ge_M₁
  have h_term_upper_tail :
      |(∫ u in (1 : ℝ)..(δ * Real.log (M : ℝ)), Real.exp (-u) / u) -
          ∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) / u| < ε / 8 :=
    hM₂ M hM_ge_M₂
  -- Euler product identity for M.smoothNumbers
  have h_euler := EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers hg_sum M
  have h_factor_pos : ∀ p ∈ M.primesBelow, 0 < 1 - (p : ℝ) ^ (-s) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
    have h1 : (p : ℝ) ^ (-s) ≤ (p : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (p : ℝ) ^ (-1 : ℝ) = 1 / (p : ℝ) := by rw [Real.rpow_neg_one, one_div]
    have h3 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have h_log_euler :
      Real.log (∑' m : M.smoothNumbers, g_mon m) =
        - ∑ p ∈ M.primesBelow, Real.log (1 - (p : ℝ) ^ (-s)) := by
    rw [← h_euler]
    change Real.log (∏ p ∈ M.primesBelow, (1 - (p : ℝ) ^ (-s))⁻¹) = _
    rw [Finset.prod_inv_distrib, Real.log_inv,
      Real.log_prod fun p hp ↦ (h_factor_pos p hp).ne']
  have h_primes_split :
      (∑ p ∈ M.primesBelow, Real.log (1 - (p : ℝ) ^ (-s))) =
        (∑ p ∈ N.primesBelow, Real.log (1 - (p : ℝ) ^ (-s))) +
          ∑ p ∈ M.primesBelow \ N.primesBelow, Real.log (1 - (p : ℝ) ^ (-s)) := by
    have hsub : N.primesBelow ⊆ M.primesBelow := Nat.primesBelow_mono hN_le_M
    rw [← Finset.sum_sdiff hsub, add_comm]
  -- Bounds for log(1 - x) expansions and Abel summation
  have h_p_quad_low := quad_low_sum_le (N := N) hδ_pos hs_eq hC_sq_eq
  have h_p_quad_up := quad_up_sum_le hN_ge2 hN_le_M hs_gt1
  have h_abel_low_total := abel_low_exp_bound (by omega : 3 ≤ N) hC₁_nn hC₁ hδ_pos hδ_le_half hδ_eq hs_eq
  have h_abel_up_total := abel_up_exp_bound hN_ge2 (by omega : N < M) hC₁_nn hC₁ hδ_pos hδ_eq hs_eq
  -- Assemble the full identity and bound every piece
  have h_prod_pos : 0 < ∏ p ∈ N.primesBelow, (1 - 1 / (p : ℝ)) := by
    refine Finset.prod_pos fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have h_log_lhs :
      Real.log (Real.log (N : ℝ) * ∏ p ∈ N.primesBelow, (1 - 1 / (p : ℝ))) =
        Real.log (Real.log (N : ℝ)) + ∑ p ∈ N.primesBelow, Real.log (1 - 1 / (p : ℝ)) := by
    rw [Real.log_mul hlogN_pos.ne' h_prod_pos.ne', Real.log_prod fun p hp ↦ ?_]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have h_total_id :
      Real.log (Real.log (N : ℝ) * ∏ p ∈ N.primesBelow, (1 - 1 / (p : ℝ))) -
          (-Real.eulerMascheroniConstant) =
        (Real.log (Real.log (N : ℝ)) - Real.log Z) +
        (Real.log Z - Real.log (∑' m : M.smoothNumbers, g_mon m)) +
        (∑ p ∈ N.primesBelow, ((Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) -
          (Real.log (1 - (p : ℝ) ^ (-s)) + (p : ℝ) ^ (-s)))) +
        (∑ p ∈ M.primesBelow \ N.primesBelow, (-Real.log (1 - (p : ℝ) ^ (-s)) - (p : ℝ) ^ (-s))) -
        ((∑ p ∈ N.primesBelow, (1 / (p : ℝ) - (p : ℝ) ^ (-s))) -
          ∫ u in (0 : ℝ)..1, (1 - Real.exp (-u)) / u) +
        ((∑ p ∈ M.primesBelow \ N.primesBelow, (p : ℝ) ^ (-s)) -
          ∫ u in (1 : ℝ)..(δ * Real.log (M : ℝ)), Real.exp (-u) / u) +
        ((∫ u in (1 : ℝ)..(δ * Real.log (M : ℝ)), Real.exp (-u) / u) -
          ∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) / u) := by
    rw [h_log_lhs, h_log_euler, h_primes_split, neg_eulerMascheroniConstant_eq_sub_integrals]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  rw [Real.dist_eq, h_total_id]
  have h_abs7 : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ,
      |a₁ + a₂ + a₃ + a₄ - a₅ + a₆ + a₇| ≤
        |a₁| + |a₂| + |a₃| + |a₄| + |a₅| + |a₆| + |a₇| := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ a₇
    have h1 := abs_add_le (a₁ + a₂ + a₃ + a₄ - a₅ + a₆) a₇
    have h2 := abs_add_le (a₁ + a₂ + a₃ + a₄ - a₅) a₆
    have h3 := abs_sub (a₁ + a₂ + a₃ + a₄) a₅
    have h4 := abs_add_le (a₁ + a₂ + a₃) a₄
    have h5 := abs_add_le (a₁ + a₂) a₃
    have h6 := abs_add_le a₁ a₂
    linarith
  have hE_abs := h_abs7
    (Real.log (Real.log (N : ℝ)) - Real.log Z)
    (Real.log Z - Real.log (∑' m : M.smoothNumbers, g_mon m))
    (∑ p ∈ N.primesBelow, ((Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) -
      (Real.log (1 - (p : ℝ) ^ (-s)) + (p : ℝ) ^ (-s))))
    (∑ p ∈ M.primesBelow \ N.primesBelow, (-Real.log (1 - (p : ℝ) ^ (-s)) - (p : ℝ) ^ (-s)))
    ((∑ p ∈ N.primesBelow, (1 / (p : ℝ) - (p : ℝ) ^ (-s))) -
      ∫ u in (0 : ℝ)..1, (1 - Real.exp (-u)) / u)
    ((∑ p ∈ M.primesBelow \ N.primesBelow, (p : ℝ) ^ (-s)) -
      ∫ u in (1 : ℝ)..(δ * Real.log (M : ℝ)), Real.exp (-u) / u)
    ((∫ u in (1 : ℝ)..(δ * Real.log (M : ℝ)), Real.exp (-u) / u) -
      ∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) / u)
  have hK_sum : δ + 2 * C_sq * δ + (2 * C₁ + 2) * δ + 2 * C₁ * δ ≤ K_err * δ := by
    rw [hK_err_eq]
    nlinarith [hδ_pos]
  have h6N : 4 / (N : ℝ) + 1 / (N : ℝ) + 1 / (N : ℝ) = 6 / (N : ℝ) := by ring
  linarith [hE_abs, h_term1, h_term_smooth, h_p_quad_low, h_p_quad_up,
    h_abel_low_total, h_abel_up_total, h_term_upper_tail, hK_sum, hK_err_δ, h_invN, h6N, hε]

end Andrica
