import Andrica.Counterexample
import Andrica.RosserIwaniecMainTerms
import Andrica.BoxRoughMainTermAsymptotics
import Andrica.VaughanPrimeDiscrepancyAssembly
import Andrica.RichertSupport

/-!
# Task `A2_04c` — Unconditional `P₂` Almost-Prime (Chen-Type) in Every Sufficiently Large Andrica Window

Isolated Neon proof task (`Andrica/Tasks/A2_04c_UnconditionalP2AndricaWindow.lean`).
Crowning unconditional worst-window milestone of Track A2 (zero exceptional set, zero RH/GRH!):
proves that for all sufficiently large `n : ℕ`, the critical Andrica window
`counterexampleInterval n = Finset.Ioc p_n ⌊(√p_n + 1)^2⌋₊` contains an almost-prime `P₂`
(`m.primeFactorsList.length ≤ 2`, i.e., a prime or a semiprime `p₁ * p₂`)!

### Complete Assembly Blueprint (~240 lines)
Uses Gate 0 verified Option A parameters (`α = 585 / 1000`, `v = 4`, `u = 137 / 100`, `Λ = 645 / 1000`):
1. Call `riBoxRoughMain_asymptotic_barrier_bounds` (`A2_04c3`) at `ε := 1 / 10000` to obtain
   `η₀ > 0`, `S₀ ≥ 20`, `Z₀ ≥ 2`; choose `η := min η₀ (1 / 10000)` and `c_z := min (1 / 4000) (1 / (4000 * S₀))`.
2. For `X` sufficiently large, set `H := ⌊2 * Real.sqrt X⌋₊ + 1`, `A := Finset.Ioc X (X + H)`,
   `D_lo := X ^ (5 / 10000)`, `D_hi := X ^ (585 / 1000)`, `z₀ := ⌊X ^ c_z⌋₊`, `z := ⌊D_hi ^ (1 / 4)⌋₊`,
   `y := D_hi ^ (100 / 137)`, and `E := expBoxUpper z₀ z η`.
3. Every `m ∈ A` satisfies `Real.log m < (3 - 645 / 1000) * Real.log y` (since `645/1000 + (137/100)/(585/1000) = 2.98688 < 3`).
4. Lower-bound `|A_z|` via `product_sieve_split_bounds` (`A2_04c2.2`), `product_sieve_main_term_factorization` (`A2_04c2.3`),
   and `eventually_product_sieve_discrepancy_level_point585` (`A2_04b3.1`, error `≤ 3 * H / (log X)^2`).
5. Partition `p ∈ (⌊y⌋₊ + 1).primesBelow \ z.primesBelow` into dyadic shells `k ∈ range (Nat.log 2 (⌊y⌋₊ + 1) + 1)`
   with `P_lo = max z (2^k)`, `P_hi = min (2 * 2^k) (⌊y⌋₊ + 1)`, `D_P = D_hi / (2 * P_lo)`, and upper-bound
   each `|((A.filter (p ∣ ·)).filter (∀ q < z, ¬ q ∣ ·))|` via `product_sieve_split_bounds` (`A2_04c2.2` on
   `(A.filter (p ∣ ·)).image (· / p)`!) + `eventually_richert_prime_twisted_discrepancy_level_point585` (`A2_04b3.2`, error `≤ (1/Λ) H / (log X)^2`).
6. Evaluate the product-sieve main terms using `riMain_asymptotic_barrier_bounds` (`A2_01e2.2`, where
   `s_lo ≥ 40` makes `riMainLower / Upper D_lo z₀ = mertensProd z₀ * (1 ± 2/10000)`) and
   `riBoxRoughMain_asymptotic_barrier_bounds` (`A2_04c3`, noting `mertensProd z₀ * V_r(z₀, z) = mertensProd z`!).
7. Approximate `∑_{z ≤ p ≤ ⌊y⌋₊} (1 / p) * (1 - u * t_p) / (1 - t_p)` by a fixed-`K` Riemann sum
   via `exists_abs_sum_prime_inv_sdiff_sub_log_log_le` (`A2_01a.2`), apply `richert_integral_exact_and_brackets`
   (`A2_03a.4`, Option A bracket `≥ 8 / 1000`) + `riM_and_riDeltaL_bounds` (`A2_01e1.1`), obtaining
   Richert sum `≥ H * mertensProd z * (riM / 1000) ≫ H / log X`.
8. Since `card_Ioc_exists_prime_sq_dvd_le` (`A2_03a.3`) bounds the `p²`-bad count by `2 * H / z + ⌊y⌋₊ = O(X^{0.428}) ≪ H / log X`,
   the remaining positive Richert weights give a lower bound for the cardinality of the rough `P₂` support.
9. Specialize to `X = nthPrime n` via `counterexampleUpper_eq` and `Nat.add_two_le_nth_prime`.

Task `A2_05` retains the eligible positive support in the integer and prime-start windows.
-/

namespace Andrica

open Finset Filter MeasureTheory ArithmeticFunction

/-! ### Section 1: Divisibility Bijections on `(A.filter (p ∣ ·)).image (· / p)` & Dyadic Shells -/

private lemma card_image_div_filter_dvd_eq (A : Finset ℕ) {p d : ℕ} (hp : 0 < p) :
    (((A.filter (p ∣ ·)).image (fun m ↦ m / p)).filter (fun n ↦ d ∣ n)).card =
      (A.filter (fun m ↦ p * d ∣ m)).card := by
  refine Finset.card_bij (fun n _ ↦ p * n) ?_ ?_ ?_
  · intro n hn
    have hn_f := Finset.mem_filter.mp hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn_f.1
    have hm_f := Finset.mem_filter.mp hm
    have hm_eq : p * (m / p) = m := Nat.mul_div_cancel' hm_f.2
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [hm_eq]; exact hm_f.1
    · exact Nat.mul_dvd_mul_left p hn_f.2
  · intro n₁ _ n₂ _ heq
    exact Nat.mul_left_cancel hp heq
  · intro m hm
    have hm_f := Finset.mem_filter.mp hm
    have hpm : p ∣ m := (dvd_mul_right p d).trans hm_f.2
    have hm_eq : p * (m / p) = m := Nat.mul_div_cancel' hpm
    refine ⟨m / p, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨m, Finset.mem_filter.mpr ⟨hm_f.1, hpm⟩, rfl⟩, ?_⟩, hm_eq⟩
    obtain ⟨k, hk⟩ := hm_f.2
    have h_eq : p * (m / p) = p * (d * k) := by rw [hm_eq, hk]; ring
    exact ⟨k, Nat.mul_left_cancel hp h_eq⟩

private lemma card_image_div_filter_rough_eq (A : Finset ℕ) {p z : ℕ}
    (hp_prime : p.Prime) (hzp : z ≤ p) :
    (((A.filter (p ∣ ·)).filter (fun m ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ m)).card : ℝ) =
      ((((A.filter (p ∣ ·)).image (fun m ↦ m / p)).filter
        (fun n ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ n)).card : ℝ) := by
  congr 1
  refine Finset.card_bij (fun m _ ↦ m / p) ?_ ?_ ?_
  · intro m hm
    have hm_f := Finset.mem_filter.mp hm
    have hm_p := Finset.mem_filter.mp hm_f.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨m, hm_f.1, rfl⟩, ?_⟩
    intro q hq hqd
    exact hm_f.2 q hq (hqd.trans (Nat.div_dvd_of_dvd hm_p.2))
  · intro m₁ hm₁ m₂ hm₂ heq
    have hm1_p := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₁).1).2
    have hm2_p := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₂).1).2
    calc
      m₁ = p * (m₁ / p) := (Nat.mul_div_cancel' hm1_p).symm
      _ = p * (m₂ / p) := by rw [heq]
      _ = m₂ := Nat.mul_div_cancel' hm2_p
  · intro n hn
    have hn_f := Finset.mem_filter.mp hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn_f.1
    have hm_p := Finset.mem_filter.mp hm
    have hm_eq : p * (m / p) = m := Nat.mul_div_cancel' hm_p.2
    refine ⟨m, Finset.mem_filter.mpr ⟨hm, ?_⟩, rfl⟩
    intro q hq hqm
    have hq_pr := (Nat.mem_primesBelow.mp hq).2
    have hq_lt : q < p := (Nat.mem_primesBelow.mp hq).1.trans_le hzp
    have hcop : Nat.Coprime q p :=
      (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq_pr.pos hq_lt)).symm
    rw [← hm_eq] at hqm
    exact hn_f.2 q hq (hcop.dvd_of_dvd_mul_left hqm)

private lemma sum_sdiff_eq_sum_dyadic_shells (z y_nat : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ (y_nat + 1).primesBelow \ z.primesBelow, f p =
      ∑ k ∈ Finset.range (Nat.log 2 (y_nat + 1) + 1),
        ∑ p ∈ (min (2 * 2 ^ k) (y_nat + 1)).primesBelow \ (max z (2 ^ k)).primesBelow, f p := by
  let L := Nat.log 2 (y_nat + 1) + 1
  let S : ℕ → Finset ℕ := fun k ↦
    (min (2 * 2 ^ k) (y_nat + 1)).primesBelow \ (max z (2 ^ k)).primesBelow
  have h_eq_biUnion : (y_nat + 1).primesBelow \ z.primesBelow = (Finset.range L).biUnion S := by
    ext p
    simp only [Finset.mem_sdiff, Nat.mem_primesBelow, Finset.mem_biUnion, Finset.mem_range, S]
    constructor
    · rintro ⟨⟨hp_lt, hp_pr⟩, hp_not_z⟩
      have hp_ge_z : z ≤ p := by
        by_contra hlt; exact hp_not_z ⟨lt_of_not_ge hlt, hp_pr⟩
      have hp_pos : 0 < p := hp_pr.pos
      have hk_mem : Nat.log 2 p < L := by
        have h1 : Nat.log 2 p ≤ Nat.log 2 (y_nat + 1) := Nat.log_mono_right hp_lt.le
        omega
      refine ⟨Nat.log 2 p, hk_mem, ⟨lt_min (by
        calc p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
          _ = 2 * 2 ^ (Nat.log 2 p) := by ring) hp_lt, hp_pr⟩, ?_⟩
      intro ⟨hlt, _⟩
      have h_pow : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 hp_pos.ne'
      omega
    · rintro ⟨k, _, ⟨hp_lt, hp_pr⟩, hp_not⟩
      refine ⟨⟨lt_of_lt_of_le hp_lt (min_le_right _ _), hp_pr⟩, ?_⟩
      intro ⟨hlt, _⟩
      exact hp_not ⟨lt_of_lt_of_le hlt (le_max_left _ _), hp_pr⟩
  have h_disj : Set.PairwiseDisjoint (Finset.range L : Set ℕ) S := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_sdiff, Nat.mem_primesBelow, S] at hp1 hp2
    have h_p1 : p < 2 * 2 ^ k₁ := lt_of_lt_of_le hp1.1.1 (min_le_left _ _)
    have h_p2 : 2 ^ k₂ ≤ p := by
      by_contra hlt
      exact hp2.2 ⟨lt_of_lt_of_le (lt_of_not_ge hlt) (le_max_right _ _), hp2.1.2⟩
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hpow : 2 * 2 ^ k₁ ≤ 2 ^ k₂ := by
        rw [show 2 * 2 ^ k₁ = 2 ^ (k₁ + 1) by ring]
        exact Nat.pow_le_pow_right (by norm_num) h12
      omega
    · have h_p2' : p < 2 * 2 ^ k₂ := lt_of_lt_of_le hp2.1.1 (min_le_left _ _)
      have h_p1' : 2 ^ k₁ ≤ p := by
        by_contra hlt
        exact hp1.2 ⟨lt_of_lt_of_le (lt_of_not_ge hlt) (le_max_right _ _), hp1.1.2⟩
      have hpow : 2 * 2 ^ k₂ ≤ 2 ^ k₁ := by
        rw [show 2 * 2 ^ k₂ = 2 ^ (k₂ + 1) by ring]
        exact Nat.pow_le_pow_right (by norm_num) h21
      omega
  rw [h_eq_biUnion, Finset.sum_biUnion h_disj]

/-! ### Section 2: `P₂` Integrand, Prime-Shell Partition & Riemann-Sum Integral Bound (`K = 10000`) -/

private noncomputable def p2Integrand (t : ℝ) : ℝ :=
  (1 - (137 / 100 : ℝ) * t) / (1 - t)

private lemma continuousOn_p2Integrand {a b : ℝ} (hb : b ≤ 100 / 137) :
    ContinuousOn p2Integrand (Set.Icc a b) := by
  have h_num : Continuous (fun x : ℝ ↦ (1 : ℝ) - (137 / 100 : ℝ) * x) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have h_den : Continuous (fun x : ℝ ↦ (1 : ℝ) - x) :=
    continuous_const.sub continuous_id
  refine h_num.continuousOn.div h_den.continuousOn fun x hx ↦ ?_
  have hx_lt : x < 1 := lt_of_le_of_lt (hx.2.trans hb) (by norm_num)
  exact sub_ne_zero.mpr (ne_of_gt hx_lt)

private lemma p2Integrand_nonneg {t : ℝ} (ht_le : t ≤ 100 / 137) : 0 ≤ p2Integrand t := by
  unfold p2Integrand
  have hnum : 0 ≤ 1 - (137 / 100 : ℝ) * t := by linarith only [ht_le]
  have hden : 0 < 1 - t := by linarith only [ht_le]
  exact div_nonneg hnum hden.le

private lemma p2Integrand_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht_lt : t < 1) : p2Integrand t ≤ 1 := by
  unfold p2Integrand
  rw [div_le_one (by linarith only [ht_lt])]
  linarith only [ht0]

private lemma p2Integrand_sub_le {t₀ t₁ : ℝ} (_ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ 100 / 137) :
    0 ≤ p2Integrand t₀ - p2Integrand t₁ ∧ p2Integrand t₀ - p2Integrand t₁ ≤ 6 * (t₁ - t₀) := by
  have h1t₀ : 0 < 1 - t₀ := by linarith only [ht₀₁, ht₁]
  have h1t₁ : 0 < 1 - t₁ := by linarith only [ht₁]
  have h_eq : p2Integrand t₀ - p2Integrand t₁ =
      (37 / 100 : ℝ) * (t₁ - t₀) / ((1 - t₀) * (1 - t₁)) := by
    unfold p2Integrand
    field_simp [h1t₀.ne', h1t₁.ne']
    ring
  have h1t₀_ge : (1 / 4 : ℝ) ≤ 1 - t₀ := by linarith only [ht₀₁, ht₁]
  have h1t₁_ge : (1 / 4 : ℝ) ≤ 1 - t₁ := by linarith only [ht₁]
  have hden_ge : (1 / 16 : ℝ) ≤ (1 - t₀) * (1 - t₁) := by nlinarith only [h1t₀_ge, h1t₁_ge]
  have hden_pos : 0 < (1 - t₀) * (1 - t₁) := mul_pos h1t₀ h1t₁
  constructor
  · rw [h_eq]
    exact div_nonneg (mul_nonneg (by norm_num) (by linarith only [ht₀₁])) hden_pos.le
  · rw [h_eq, div_le_iff₀ hden_pos]
    have h1 : (37 / 100 : ℝ) * (t₁ - t₀) ≤ 6 * ((1 - t₀) * (1 - t₁)) * 0 +
        (6 * (t₁ - t₀)) * (1 / 16 : ℝ) := by linarith only [ht₀₁]
    have h2 : (6 * (t₁ - t₀)) * (1 / 16 : ℝ) ≤ (6 * (t₁ - t₀)) * ((1 - t₀) * (1 - t₁)) :=
      mul_le_mul_of_nonneg_left hden_ge (by linarith only [ht₀₁])
    linarith only [h1, h2]

private lemma sum_sdiff_telescope_range_p2 (w : ℕ → ℕ) (hw : ∀ j : ℕ, w j ≤ w (j + 1))
    (g : ℕ → ℝ) (K : ℕ) :
    ∑ p ∈ (w K).primesBelow \ (w 0).primesBelow, g p =
      ∑ j ∈ Finset.range K, ∑ p ∈ (w (j + 1)).primesBelow \ (w j).primesBelow, g p := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h0K : w 0 ≤ w K := monotone_nat_of_le_succ hw (Nat.zero_le K)
    have hsub1 : (w 0).primesBelow ⊆ (w K).primesBelow := Nat.primesBelow_mono h0K
    have hsub2 : (w K).primesBelow ⊆ (w (K + 1)).primesBelow := Nat.primesBelow_mono (hw K)
    have h_union :
        (w (K + 1)).primesBelow \ (w 0).primesBelow =
          ((w K).primesBelow \ (w 0).primesBelow) ∪
            ((w (K + 1)).primesBelow \ (w K).primesBelow) := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro ⟨hp1, hp0⟩
        by_cases hpK : p ∈ (w K).primesBelow
        · exact Or.inl ⟨hpK, hp0⟩
        · exact Or.inr ⟨hp1, hpK⟩
      · rintro (⟨hpK, hp0⟩ | ⟨hp1, hpK⟩)
        · exact ⟨hsub2 hpK, hp0⟩
        · exact ⟨hp1, fun hp0 ↦ hpK (hsub1 hp0)⟩
    have h_disj :
        Disjoint ((w K).primesBelow \ (w 0).primesBelow)
          ((w (K + 1)).primesBelow \ (w K).primesBelow) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_sdiff.mp hp2).2 (Finset.mem_sdiff.mp hp1).1
    rw [Finset.sum_range_succ, ← ih, h_union, Finset.sum_union h_disj]

private lemma riemann_p2_step_integral {t₀ t₁ : ℝ} (ht₀ : 1 / 4 ≤ t₀) (ht₀₁ : t₀ ≤ t₁)
    (ht₁ : t₁ ≤ 100 / 137) :
    p2Integrand t₀ * Real.log (t₁ / t₀) ≤
      (∫ t in t₀..t₁, p2Integrand t * (1 / t)) +
        (6 * (t₁ - t₀) / (1 / 4 : ℝ)) * (t₁ - t₀) := by
  have ht₀_pos : 0 < t₀ := by linarith only [ht₀]
  have ht₁_pos : 0 < t₁ := by linarith only [ht₀, ht₀₁]
  have h_log_eq : Real.log (t₁ / t₀) = ∫ t in t₀..t₁, (1 / t) := by
    have h := integral_inv_of_pos ht₀_pos ht₁_pos
    simpa only [one_div] using h.symm
  have h_lhs_eq : p2Integrand t₀ * ∫ t in t₀..t₁, (1 / t) =
      ∫ t in t₀..t₁, p2Integrand t₀ * (1 / t) :=
    (intervalIntegral.integral_const_mul (p2Integrand t₀) (fun t : ℝ ↦ 1 / t)).symm
  have h_cont1 : ContinuousOn (fun t : ℝ ↦ p2Integrand t₀ * (1 / t)) (Set.Icc t₀ t₁) :=
    continuousOn_const.mul (continuousOn_const.div continuousOn_id fun t ht ↦
      by linarith only [ht.1, ht₀])
  have h_cont2 : ContinuousOn (fun t : ℝ ↦ p2Integrand t * (1 / t)) (Set.Icc t₀ t₁) :=
    (continuousOn_p2Integrand ht₁).mul (continuousOn_const.div continuousOn_id fun t ht ↦
      by linarith only [ht.1, ht₀])
  have hi1 := h_cont1.intervalIntegrable_of_Icc (μ := volume) ht₀₁
  have hi2 := h_cont2.intervalIntegrable_of_Icc (μ := volume) ht₀₁
  have h_sub_eq :
      (∫ t in t₀..t₁, p2Integrand t₀ * (1 / t)) - (∫ t in t₀..t₁, p2Integrand t * (1 / t)) =
        ∫ t in t₀..t₁, (p2Integrand t₀ * (1 / t) - p2Integrand t * (1 / t)) :=
    (intervalIntegral.integral_sub hi1 hi2).symm
  have h_mono :
      ∫ t in t₀..t₁, (p2Integrand t₀ * (1 / t) - p2Integrand t * (1 / t)) ≤
        ∫ _ in t₀..t₁, (6 * (t₁ - t₀) / (1 / 4 : ℝ)) := by
    refine intervalIntegral.integral_mono_on ht₀₁ (hi1.sub hi2)
      (_root_.intervalIntegrable_const (c := 6 * (t₁ - t₀) / (1 / 4 : ℝ)) (μ := volume)) fun t ht ↦ ?_
    have h_sub_le := p2Integrand_sub_le (by linarith only [ht₀]) ht.1 (ht.2.trans ht₁)
    have h_diff2 : p2Integrand t₀ - p2Integrand t ≤ 6 * (t₁ - t₀) := by
      linarith only [h_sub_le.2, ht.2]
    have h_inv : 1 / t ≤ 1 / (1 / 4 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (ht₀.trans ht.1)
    calc p2Integrand t₀ * (1 / t) - p2Integrand t * (1 / t)
        = (p2Integrand t₀ - p2Integrand t) * (1 / t) := by ring
      _ ≤ (6 * (t₁ - t₀)) * (1 / (1 / 4 : ℝ)) :=
          mul_le_mul h_diff2 h_inv (div_nonneg zero_le_one (by linarith only [ht₀, ht.1]))
            (by linarith only [ht₀₁])
      _ = 6 * (t₁ - t₀) / (1 / 4 : ℝ) := by ring
  rw [intervalIntegral.integral_const, smul_eq_mul] at h_mono
  rw [h_log_eq, h_lhs_eq]
  linarith only [h_sub_eq, h_mono,
    show (t₁ - t₀) * (6 * (t₁ - t₀) / (1 / 4 : ℝ)) =
      (6 * (t₁ - t₀) / (1 / 4 : ℝ)) * (t₁ - t₀) by ring]

private lemma sum_integral_adjacent_range_p2 (f : ℝ → ℝ) (t : ℕ → ℝ) (K : ℕ)
    (hf : ∀ j : ℕ, j < K → IntervalIntegrable f volume (t j) (t (j + 1))) :
    IntervalIntegrable f volume (t 0) (t K) ∧
      ∑ j ∈ Finset.range K, ∫ x in t j..t (j + 1), f x = ∫ x in t 0..t K, f x := by
  induction K with
  | zero => simp [IntervalIntegrable.refl]
  | succ K ih =>
    have ih' := ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)
    have hK := hf K (Nat.lt_succ_self K)
    refine ⟨ih'.1.trans hK, ?_⟩
    rw [Finset.sum_range_succ, ih'.2]
    exact intervalIntegral.integral_add_adjacent_intervals ih'.1 hK

private lemma riemann_p2_shell_bound_core {C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      |(∑ p ∈ z.primesBelow \ w.primesBelow, (1 / (p : ℝ))) -
          Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))| ≤ C / Real.log (w : ℝ))
    {D : ℝ} (hD_gt1 : 1 < D) (hD_log : max 300 (10000 * 10000 * (16 + 4 * C)) ≤ Real.log D)
    {z y_nat : ℕ} (hz_ge : (10000 : ℝ) ≤ (z : ℝ))
    (hz_ub : (z : ℝ) ≤ D ^ (1 / 4 : ℝ)) (hy_ub : (y_nat : ℝ) ≤ D ^ (100 / 137 : ℝ))
    (t : ℕ → ℝ) (ht_ge_a : ∀ j : ℕ, 1 / 4 ≤ t j) (ht_mono : ∀ j : ℕ, t j ≤ t (j + 1))
    (ht_le_b : ∀ j : ℕ, j ≤ 10000 → t j ≤ 100 / 137)
    (ht0_eq : t 0 = 1 / 4) (htK_eq : t 10000 = 100 / 137)
    (ht_step : ∀ j : ℕ, t (j + 1) - t j = (100 / 137 - 1 / 4) / 10000)
    (w : ℕ → ℕ) (hw_mono : ∀ j : ℕ, w j ≤ w (j + 1)) (hw_ge2 : ∀ j : ℕ, 2 ≤ w j)
    (hw_lb : ∀ j : ℕ, D ^ t j < (w j : ℝ)) (hw_ub : ∀ j : ℕ, (w j : ℝ) ≤ D ^ t j + 1)
    (hw0_eq : w 0 = z + 1) (hwK_eq : w 10000 = y_nat + 1) :
    ∑ p ∈ (y_nat + 1).primesBelow \ z.primesBelow,
        p2Integrand (Real.log (p : ℝ) / Real.log D) * (1 / (p : ℝ)) ≤
      ((137 / 100 : ℝ) * Real.log ((4 : ℝ) / (137 / 100 : ℝ)) -
        ((137 / 100 : ℝ) - 1) * Real.log (((4 : ℝ) - 1) / ((137 / 100 : ℝ) - 1))) + 8 / 10000 := by
  have hD_pos : 0 < D := by linarith only [hD_gt1]
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  have hlogD_300 : 300 ≤ Real.log D := (le_max_left _ _).trans hD_log
  have hlogD_big : 10000 * 10000 * (16 + 4 * C) ≤ Real.log D := (le_max_right _ _).trans hD_log
  have hz_pos : (0 : ℝ) < (z : ℝ) := by linarith only [hz_ge]
  have h_sub_insert :
      (y_nat + 1).primesBelow \ z.primesBelow ⊆
        insert z ((w 10000).primesBelow \ (w 0).primesBelow) := by
    intro p hp
    have hp_mem := Finset.mem_sdiff.mp hp
    have hp_lt : p < y_nat + 1 := (Nat.mem_primesBelow.mp hp_mem.1).1
    have hp_pr := (Nat.mem_primesBelow.mp hp_mem.1).2
    have hp_ge_z : z ≤ p := by
      by_contra hlt; exact hp_mem.2 (Nat.mem_primesBelow.mpr ⟨lt_of_not_ge hlt, hp_pr⟩)
    rw [Finset.mem_insert]
    rcases eq_or_lt_of_le hp_ge_z with rfl | hgt
    · exact Or.inl rfl
    · refine Or.inr (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
      · rw [hwK_eq]; exact Nat.mem_primesBelow.mpr ⟨hp_lt, hp_pr⟩
      · rw [hw0_eq]; intro h; exact absurd (Nat.mem_primesBelow.mp h).1 (by omega)
  have h_term_nn : ∀ p ∈ insert z ((w 10000).primesBelow \ (w 0).primesBelow),
      0 ≤ p2Integrand (Real.log (p : ℝ) / Real.log D) * (1 / (p : ℝ)) := by
    intro p hp
    have hp_le_y : (p : ℝ) ≤ D ^ (100 / 137 : ℝ) := by
      rcases Finset.mem_insert.mp hp with rfl | hp_sdiff
      · exact hz_ub.trans (Real.rpow_le_rpow_of_exponent_le hD_gt1.le (by norm_num))
      · have hp_lt : p < w 10000 := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp_sdiff).1).1
        rw [hwK_eq] at hp_lt
        exact (by exact_mod_cast Nat.lt_succ_iff.mp hp_lt : (p : ℝ) ≤ (y_nat : ℝ)).trans hy_ub
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      rcases Finset.mem_insert.mp hp with rfl | hp_sdiff
      · exact hz_pos
      · exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp_sdiff).1).2.pos
    have htp_le : Real.log (p : ℝ) / Real.log D ≤ 100 / 137 := by
      rw [div_le_iff₀ hlogD_pos]
      calc Real.log (p : ℝ) ≤ Real.log (D ^ (100 / 137 : ℝ)) := Real.log_le_log hp_pos hp_le_y
        _ = (100 / 137 : ℝ) * Real.log D := Real.log_rpow hD_pos _
    exact mul_nonneg (p2Integrand_nonneg htp_le) (by positivity)
  have h_split_z :
      ∑ p ∈ (y_nat + 1).primesBelow \ z.primesBelow,
          p2Integrand (Real.log (p : ℝ) / Real.log D) * (1 / (p : ℝ)) ≤
        p2Integrand (Real.log (z : ℝ) / Real.log D) * (1 / (z : ℝ)) +
          ∑ p ∈ (w 10000).primesBelow \ (w 0).primesBelow,
            p2Integrand (Real.log (p : ℝ) / Real.log D) * (1 / (p : ℝ)) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg h_sub_insert fun p hp _ ↦ h_term_nn p hp
    have hz_not_mem : z ∉ (w 10000).primesBelow \ (w 0).primesBelow := by
      intro hmem
      have h_mem_w0 := (Finset.mem_sdiff.mp hmem).2
      rw [hw0_eq] at h_mem_w0
      have hz_lt : z < z + 1 := Nat.lt_succ_self z
      exact absurd (Finset.mem_sdiff.mp hmem).1 (by
        intro h_pr
        exact h_mem_w0 (Nat.mem_primesBelow.mpr ⟨hz_lt, (Nat.mem_primesBelow.mp h_pr).2⟩))
    rw [Finset.sum_insert hz_not_mem] at h1
    exact h1
  have hz_term_le : p2Integrand (Real.log (z : ℝ) / Real.log D) * (1 / (z : ℝ)) ≤ 1 / 10000 := by
    have htz_le : Real.log (z : ℝ) / Real.log D ≤ 1 / 4 := by
      rw [div_le_iff₀ hlogD_pos]
      calc Real.log (z : ℝ) ≤ Real.log (D ^ (1 / 4 : ℝ)) := Real.log_le_log hz_pos hz_ub
        _ = (1 / 4 : ℝ) * Real.log D := Real.log_rpow hD_pos _
    have htz_nn : 0 ≤ Real.log (z : ℝ) / Real.log D :=
      div_nonneg (Real.log_nonneg (by linarith only [hz_ge])) hlogD_pos.le
    have hf_le1 : p2Integrand (Real.log (z : ℝ) / Real.log D) ≤ 1 :=
      p2Integrand_le_one htz_nn (by linarith only [htz_le])
    have h1_z : 1 / (z : ℝ) ≤ 1 / 10000 :=
      one_div_le_one_div_of_le (by norm_num) hz_ge
    calc p2Integrand (Real.log (z : ℝ) / Real.log D) * (1 / (z : ℝ))
        ≤ 1 * (1 / 10000 : ℝ) := mul_le_mul hf_le1 h1_z (by positivity) zero_le_one
      _ = 1 / 10000 := by norm_num
  have h_shell_sum :
      ∑ p ∈ (w 10000).primesBelow \ (w 0).primesBelow,
          p2Integrand (Real.log (p : ℝ) / Real.log D) * (1 / (p : ℝ)) ≤
        ∑ j ∈ Finset.range 10000,
          p2Integrand (t j) * ∑ p ∈ (w (j + 1)).primesBelow \ (w j).primesBelow, (1 / (p : ℝ)) := by
    rw [sum_sdiff_telescope_range_p2 w hw_mono _ 10000]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt : j < 10000 := Finset.mem_range.mp hj
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_mem := Finset.mem_sdiff.mp hp
    have hp_lt_w1 : p < w (j + 1) := (Nat.mem_primesBelow.mp hp_mem.1).1
    have hp_pr := (Nat.mem_primesBelow.mp hp_mem.1).2
    have hp_ge_wj : w j ≤ p := by
      by_contra hlt; exact hp_mem.2 (Nat.mem_primesBelow.mpr ⟨lt_of_not_ge hlt, hp_pr⟩)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
    have hp_gt_pow : D ^ t j < (p : ℝ) := by
      have h2 : (w j : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge_wj
      linarith only [hw_lb j, h2]
    have hp_le_y : (p : ℝ) ≤ D ^ (100 / 137 : ℝ) := by
      have hw_le_K : w (j + 1) ≤ w 10000 := monotone_nat_of_le_succ hw_mono (by omega : j + 1 ≤ 10000)
      have hp_lt_K : p < y_nat + 1 := hwK_eq ▸ (hp_lt_w1.trans_le hw_le_K)
      have hp_le_fl : (p : ℝ) ≤ (y_nat : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hp_lt_K
      exact hp_le_fl.trans hy_ub
    have htp_ge : t j ≤ Real.log (p : ℝ) / Real.log D := by
      rw [le_div_iff₀ hlogD_pos]
      calc t j * Real.log D = Real.log (D ^ t j) := (Real.log_rpow hD_pos _).symm
        _ ≤ Real.log (p : ℝ) := Real.log_le_log (by positivity) hp_gt_pow.le
    have htp_le : Real.log (p : ℝ) / Real.log D ≤ 100 / 137 := by
      rw [div_le_iff₀ hlogD_pos]
      calc Real.log (p : ℝ) ≤ Real.log (D ^ (100 / 137 : ℝ)) := Real.log_le_log hp_pos hp_le_y
        _ = (100 / 137 : ℝ) * Real.log D := Real.log_rpow hD_pos _
    have h_sub := (p2Integrand_sub_le (by linarith only [ht_ge_a j]) htp_ge htp_le).1
    have h_f : p2Integrand (Real.log (p : ℝ) / Real.log D) ≤ p2Integrand (t j) := by linarith only [h_sub]
    exact mul_le_mul_of_nonneg_right h_f (by positivity)
  have h_shell_mert :
      ∑ j ∈ Finset.range 10000,
          p2Integrand (t j) * ∑ p ∈ (w (j + 1)).primesBelow \ (w j).primesBelow, (1 / (p : ℝ)) ≤
        ∑ j ∈ Finset.range 10000,
          (p2Integrand (t j) * Real.log (t (j + 1) / t j) + (16 + 4 * C) / Real.log D) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt : j < 10000 := Finset.mem_range.mp hj
    have ht_j_pos : 0 < t j := by linarith only [ht_ge_a j]
    have ht_j1_pos : 0 < t (j + 1) := by linarith only [ht_ge_a (j + 1)]
    have h_mert := hC (w j) (w (j + 1)) (hw_ge2 j) (hw_mono j)
    have h_sum_le := (abs_le.mp h_mert).2
    have h_wj_pos : (0 : ℝ) < (w j : ℝ) := by exact_mod_cast (by have := hw_ge2 j; omega : 0 < w j)
    have h_wj1_pos : (0 : ℝ) < (w (j + 1) : ℝ) := by exact_mod_cast (by have := hw_ge2 (j + 1); omega : 0 < w (j + 1))
    have h_wj_lb : t j * Real.log D ≤ Real.log (w j : ℝ) := by
      calc t j * Real.log D = Real.log (D ^ t j) := (Real.log_rpow hD_pos _).symm
        _ ≤ Real.log (w j : ℝ) := Real.log_le_log (by positivity) (hw_lb j).le
    have h_wj_lb_a : (1 / 4 : ℝ) * Real.log D ≤ Real.log (w j : ℝ) :=
      (mul_le_mul_of_nonneg_right (ht_ge_a j) hlogD_pos.le).trans h_wj_lb
    have h_logwj_pos : 0 < Real.log (w j : ℝ) := by linarith only [h_wj_lb_a, hlogD_pos]
    have h_wj1_ub : Real.log (w (j + 1) : ℝ) ≤ Real.log 2 + t (j + 1) * Real.log D := by
      have h_pow1 : 1 ≤ D ^ t (j + 1) := Real.one_le_rpow hD_gt1.le (by linarith only [ht_j1_pos])
      have h1 : (w (j + 1) : ℝ) ≤ 2 * D ^ t (j + 1) := by linarith only [hw_ub (j + 1), h_pow1]
      calc Real.log (w (j + 1) : ℝ) ≤ Real.log (2 * D ^ t (j + 1)) := Real.log_le_log h_wj1_pos h1
        _ = Real.log 2 + Real.log (D ^ t (j + 1)) := Real.log_mul (by norm_num) (by positivity)
        _ = Real.log 2 + t (j + 1) * Real.log D := by rw [Real.log_rpow hD_pos]
    have h_ratio_ub : Real.log (w (j + 1) : ℝ) / Real.log (w j : ℝ) ≤
        (t (j + 1) / t j) * (1 + 16 / Real.log D) := by
      have h1 : Real.log (w (j + 1) : ℝ) / Real.log (w j : ℝ) ≤
          (Real.log 2 + t (j + 1) * Real.log D) / (t j * Real.log D) :=
        div_le_div₀ (add_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (mul_pos ht_j1_pos hlogD_pos)).le
          h_wj1_ub (mul_pos ht_j_pos hlogD_pos) h_wj_lb
      have h2 : (Real.log 2 + t (j + 1) * Real.log D) / (t j * Real.log D) =
          (t (j + 1) / t j) * (1 + Real.log 2 / (t (j + 1) * Real.log D)) := by
        field_simp [ht_j_pos.ne', ht_j1_pos.ne', hlogD_pos.ne']; ring
      have h3 : Real.log 2 / (t (j + 1) * Real.log D) ≤ 16 / Real.log D := by
        have h_log2 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
        have h_den : (1 / 16 : ℝ) * Real.log D ≤ t (j + 1) * Real.log D := by
          have := ht_ge_a (j + 1)
          nlinarith only [this, hlogD_pos]
        rw [div_le_div_iff₀ (mul_pos ht_j1_pos hlogD_pos) hlogD_pos]
        nlinarith only [h_log2, h_den, hlogD_pos]
      have h_tr_nn : 0 ≤ t (j + 1) / t j := div_nonneg ht_j1_pos.le ht_j_pos.le
      linarith only [h1, h2, mul_le_mul_of_nonneg_left h3 h_tr_nn]
    have h_log_ratio :
        Real.log (Real.log (w (j + 1) : ℝ) / Real.log (w j : ℝ)) ≤
          Real.log (t (j + 1) / t j) + 16 / Real.log D := by
      have h_logwj1_pos : 0 < Real.log (w (j + 1) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by have := hw_ge2 (j + 1); omega : 1 < w (j + 1)))
      have h_lhs_pos : 0 < Real.log (w (j + 1) : ℝ) / Real.log (w j : ℝ) :=
        div_pos h_logwj1_pos h_logwj_pos
      have h1 := Real.log_le_log h_lhs_pos h_ratio_ub
      have h2 : Real.log ((t (j + 1) / t j) * (1 + 16 / Real.log D)) =
          Real.log (t (j + 1) / t j) + Real.log (1 + 16 / Real.log D) :=
        Real.log_mul (div_pos ht_j1_pos ht_j_pos).ne' (by positivity)
      have h3 : Real.log (1 + 16 / Real.log D) ≤ 16 / Real.log D := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 16 / Real.log D)
        linarith only [this]
      linarith only [h1, h2, h3]
    have h_C_term : C / Real.log (w j : ℝ) ≤ (4 * C) / Real.log D := by
      have h1 : (1 / 4 : ℝ) * Real.log D ≤ Real.log (w j : ℝ) := by linarith only [h_wj_lb_a, hlogD_pos]
      rw [div_le_div_iff₀ h_logwj_pos hlogD_pos]
      nlinarith only [h1, hC_pos, hlogD_pos]
    have h_f_nn : 0 ≤ p2Integrand (t j) := p2Integrand_nonneg (ht_le_b j (by omega))
    have h_f_le1 : p2Integrand (t j) ≤ 1 :=
      p2Integrand_le_one (by linarith only [ht_j_pos]) (by linarith only [ht_le_b j (by omega)])
    have h_sum_ub :
        ∑ p ∈ (w (j + 1)).primesBelow \ (w j).primesBelow, (1 / (p : ℝ)) ≤
          Real.log (t (j + 1) / t j) + (16 + 4 * C) / Real.log D := by
      linarith only [h_sum_le, h_log_ratio, h_C_term,
        show (16 + 4 * C) / Real.log D = 16 / Real.log D + 4 * C / Real.log D by ring]
    have h_mul := mul_le_mul_of_nonneg_left h_sum_ub h_f_nn
    have h_err_mul : p2Integrand (t j) * ((16 + 4 * C) / Real.log D) ≤ (16 + 4 * C) / Real.log D := by
      exact mul_le_of_le_one_left (by positivity) h_f_le1
    linarith only [h_mul, h_err_mul]
  have h_riem :
      ∑ j ∈ Finset.range 10000, p2Integrand (t j) * Real.log (t (j + 1) / t j) ≤
        (∫ x in (1 / 4 : ℝ)..(100 / 137 : ℝ), p2Integrand x * (1 / x)) + 6 / 10000 := by
    have h_steps :
        ∑ j ∈ Finset.range 10000, p2Integrand (t j) * Real.log (t (j + 1) / t j) ≤
          ∑ j ∈ Finset.range 10000,
            ((∫ x in t j..t (j + 1), p2Integrand x * (1 / x)) +
              (6 * (t (j + 1) - t j) / (1 / 4 : ℝ)) * (t (j + 1) - t j)) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_lt : j < 10000 := Finset.mem_range.mp hj
      exact riemann_p2_step_integral (ht_ge_a j) (ht_mono j) (ht_le_b (j + 1) (by omega))
    have h_int_cont : ContinuousOn (fun x : ℝ ↦ p2Integrand x * (1 / x)) (Set.Icc (t 0) (t 10000)) :=
      (continuousOn_p2Integrand (htK_eq ▸ le_rfl)).mul
        (continuousOn_const.div continuousOn_id fun x hx ↦ by linarith only [hx.1, ht0_eq])
    have h_all_int := h_int_cont.intervalIntegrable_of_Icc (μ := volume) (by linarith only [ht0_eq, htK_eq])
    have h_j_int : ∀ j : ℕ, j < 10000 →
        IntervalIntegrable (fun x : ℝ ↦ p2Integrand x * (1 / x)) volume (t j) (t (j + 1)) := by
      intro j hj
      exact h_all_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by linarith only [ht0_eq, htK_eq])]; exact ⟨ht0_eq ▸ ht_ge_a j, (ht_mono j).trans (htK_eq ▸ ht_le_b (j + 1) (by omega))⟩)
        (by rw [Set.uIcc_of_le (by linarith only [ht0_eq, htK_eq])]; exact ⟨(ht0_eq ▸ ht_ge_a j).trans (ht_mono j), htK_eq ▸ ht_le_b (j + 1) (by omega)⟩))
    have h_adj := (sum_integral_adjacent_range_p2 (fun x : ℝ ↦ p2Integrand x * (1 / x)) t 10000 h_j_int).2
    rw [ht0_eq, htK_eq] at h_adj
    have h_step_sum :
        ∑ j ∈ Finset.range 10000,
            ((∫ x in t j..t (j + 1), p2Integrand x * (1 / x)) +
              (6 * (t (j + 1) - t j) / (1 / 4 : ℝ)) * (t (j + 1) - t j)) =
          (∫ x in (1 / 4 : ℝ)..(100 / 137 : ℝ), p2Integrand x * (1 / x)) +
            ∑ j ∈ Finset.range 10000, (6 * (t (j + 1) - t j) / (1 / 4 : ℝ)) * (t (j + 1) - t j) := by
      rw [Finset.sum_add_distrib, h_adj]
    have h_err_riem :
        ∑ j ∈ Finset.range 10000, (6 * (t (j + 1) - t j) / (1 / 4 : ℝ)) * (t (j + 1) - t j) ≤
          6 / 10000 := by
      have h_each : ∀ j ∈ Finset.range 10000,
          (6 * (t (j + 1) - t j) / (1 / 4 : ℝ)) * (t (j + 1) - t j) ≤ (6 / 10000 : ℝ) / 10000 := by
        intro j _
        rw [ht_step j]
        norm_num
      calc ∑ j ∈ Finset.range 10000, (6 * (t (j + 1) - t j) / (1 / 4 : ℝ)) * (t (j + 1) - t j)
          ≤ ∑ _ ∈ Finset.range 10000, ((6 / 10000 : ℝ) / 10000) := Finset.sum_le_sum h_each
        _ = 6 / 10000 := by simp; norm_num
    linarith only [h_steps, h_step_sum, h_err_riem]
  have h_log_err_sum :
      ∑ j ∈ Finset.range 10000, ((16 + 4 * C) / Real.log D) ≤ 1 / 10000 := by
    have h1 : (10000 : ℝ) * ((16 + 4 * C) / Real.log D) ≤ 1 / 10000 := by
      rw [show (10000 : ℝ) * ((16 + 4 * C) / Real.log D) = (10000 * (16 + 4 * C)) / Real.log D by ring,
        div_le_iff₀ hlogD_pos]
      linarith only [hlogD_big]
    have h2 : ∑ _ ∈ Finset.range 10000, ((16 + 4 * C) / Real.log D) =
        (10000 : ℝ) * ((16 + 4 * C) / Real.log D) := by simp
    linarith only [h1, h2]
  have h_int_eq :
      ∫ x in (1 / 4 : ℝ)..(100 / 137 : ℝ), p2Integrand x * (1 / x) =
        (137 / 100 : ℝ) * Real.log ((4 : ℝ) / (137 / 100 : ℝ)) -
          ((137 / 100 : ℝ) - 1) * Real.log (((4 : ℝ) - 1) / ((137 / 100 : ℝ) - 1)) := by
    have h_ex := richert_integral_exact_and_brackets.1 (137 / 100) 4 (by norm_num) (by norm_num)
    have h_a : (1 / (4 : ℝ)) = 1 / 4 := by norm_num
    have h_b : (1 / (137 / 100 : ℝ)) = 100 / 137 := by norm_num
    rw [h_a, h_b] at h_ex
    rw [← h_ex]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    unfold p2Integrand; ring
  have h_sum_split :
      ∑ j ∈ Finset.range 10000,
          (p2Integrand (t j) * Real.log (t (j + 1) / t j) + (16 + 4 * C) / Real.log D) =
        ∑ j ∈ Finset.range 10000, p2Integrand (t j) * Real.log (t (j + 1) / t j) +
          ∑ j ∈ Finset.range 10000, ((16 + 4 * C) / Real.log D) := Finset.sum_add_distrib
  linarith only [h_split_z, hz_term_le, h_shell_sum, h_shell_mert, h_sum_split, h_riem,
    h_log_err_sum, h_int_eq]

private lemma riemann_p2_shell_bound {C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      |(∑ p ∈ z.primesBelow \ w.primesBelow, (1 / (p : ℝ))) -
          Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))| ≤ C / Real.log (w : ℝ))
    {D : ℝ} (hD_gt1 : 1 < D) (hD_log : max 300 (10000 * 10000 * (16 + 4 * C)) ≤ Real.log D)
    (hz_ge : (10000 : ℝ) ≤ (⌊D ^ (1 / 4 : ℝ)⌋₊ : ℝ)) :
    ∑ p ∈ (⌊D ^ (100 / 137 : ℝ)⌋₊ + 1).primesBelow \ (⌊D ^ (1 / 4 : ℝ)⌋₊).primesBelow,
        p2Integrand (Real.log (p : ℝ) / Real.log D) * (1 / (p : ℝ)) ≤
      ((137 / 100 : ℝ) * Real.log ((4 : ℝ) / (137 / 100 : ℝ)) -
        ((137 / 100 : ℝ) - 1) * Real.log (((4 : ℝ) - 1) / ((137 / 100 : ℝ) - 1))) + 8 / 10000 := by
  let t : ℕ → ℝ := fun j ↦ (1 / 4 : ℝ) + (j : ℝ) * (((100 / 137 : ℝ) - 1 / 4) / 10000)
  let w : ℕ → ℕ := fun j ↦ ⌊D ^ t j⌋₊ + 1
  have ht_mono : ∀ j : ℕ, t j ≤ t (j + 1) := fun j ↦ by dsimp [t]; push_cast; norm_num
  have ht_ge_a : ∀ j : ℕ, 1 / 4 ≤ t j := fun j ↦ by
    dsimp [t]; have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; nlinarith only [hj]
  have ht_le_b : ∀ j : ℕ, j ≤ 10000 → t j ≤ 100 / 137 := fun j hj ↦ by
    dsimp [t]
    have hjr : (j : ℝ) ≤ 10000 := by exact_mod_cast hj
    nlinarith only [hjr]
  have ht0_eq : t 0 = 1 / 4 := by simp [t]
  have htK_eq : t 10000 = 100 / 137 := by dsimp [t]; norm_num
  have ht_step : ∀ j : ℕ, t (j + 1) - t j = (100 / 137 - 1 / 4) / 10000 := fun j ↦ by
    dsimp [t]; push_cast; ring
  have hw_mono : ∀ j : ℕ, w j ≤ w (j + 1) := fun j ↦ by
    dsimp [w]
    exact Nat.succ_le_succ (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hD_gt1.le (ht_mono j)))
  have hw_ge2 : ∀ j : ℕ, 2 ≤ w j := fun j ↦ by
    have h1 : D ^ (1 / 4 : ℝ) ≤ D ^ t j := Real.rpow_le_rpow_of_exponent_le hD_gt1.le (ht_ge_a j)
    have h2 : (10000 : ℝ) ≤ D ^ (1 / 4 : ℝ) := by
      have hfl : (⌊D ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ D ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
      linarith only [hz_ge, hfl]
    have h4 : 1 ≤ ⌊D ^ t j⌋₊ := Nat.le_floor (by norm_num; linarith only [h1, h2])
    dsimp [w]; omega
  exact riemann_p2_shell_bound_core hC_pos hC hD_gt1 hD_log hz_ge
    (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
    t ht_ge_a ht_mono ht_le_b ht0_eq htK_eq ht_step w hw_mono hw_ge2
    (fun j ↦ by dsimp [w]; push_cast; exact Nat.lt_floor_add_one _)
    (fun j ↦ by dsimp [w]; push_cast; linarith only [Nat.floor_le (by positivity : 0 ≤ D ^ t j)])
    (by simp [w, ht0_eq]) (by simp [w, htK_eq])

private lemma p2_prime_inv_sum_le_two {C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      |(∑ p ∈ z.primesBelow \ w.primesBelow, (1 / (p : ℝ))) -
          Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))| ≤ C / Real.log (w : ℝ))
    {D : ℝ} (hD_gt1 : 1 < D) (hD_log : max 300 (10000 * 10000 * (16 + 4 * C)) ≤ Real.log D)
    (hz_ge : (10000 : ℝ) ≤ (⌊D ^ (1 / 4 : ℝ)⌋₊ : ℝ)) :
    ∑ p ∈ (⌊D ^ (100 / 137 : ℝ)⌋₊ + 1).primesBelow \ (⌊D ^ (1 / 4 : ℝ)⌋₊).primesBelow,
        (1 / (p : ℝ)) ≤ 2 := by
  have hD_pos : 0 < D := by linarith only [hD_gt1]
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  have hlogD_300 : 300 ≤ Real.log D := (le_max_left _ _).trans hD_log
  have hlogD_big : 10000 * 10000 * (16 + 4 * C) ≤ Real.log D := (le_max_right _ _).trans hD_log
  set z := ⌊D ^ (1 / 4 : ℝ)⌋₊
  set y_nat := ⌊D ^ (100 / 137 : ℝ)⌋₊
  have hz_ge10000 : 10000 ≤ z := by exact_mod_cast hz_ge
  have hz_ge2 : 2 ≤ z := by omega
  have hz_pos : (0 : ℝ) < (z : ℝ) := by linarith only [hz_ge]
  have h_rpow_le : D ^ (1 / 4 : ℝ) ≤ D ^ (100 / 137 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hD_gt1.le (by norm_num)
  have hzy : z ≤ y_nat + 1 := Nat.le_succ_of_le (Nat.floor_mono h_rpow_le)
  have h_mert := (abs_le.mp (hC z (y_nat + 1) hz_ge2 hzy)).2
  have h_log_z_lb : (1 / 4 : ℝ) * Real.log D - 1 / 10000 ≤ Real.log (z : ℝ) := by
    have hD14_pos : 0 < D ^ (1 / 4 : ℝ) := by positivity
    have h_lt : D ^ (1 / 4 : ℝ) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
    have h_sub : Real.log (D ^ (1 / 4 : ℝ)) - Real.log (z : ℝ) ≤ 1 / (z : ℝ) := by
      rw [← Real.log_div hD14_pos.ne' hz_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hD14_pos hz_pos)
      have h2 : D ^ (1 / 4 : ℝ) / (z : ℝ) - 1 ≤ 1 / (z : ℝ) := by
        rw [div_sub_one hz_pos.ne']; exact div_le_div_of_nonneg_right (by linarith only [h_lt]) hz_pos.le
      linarith only [h1, h2]
    rw [Real.log_rpow hD_pos] at h_sub
    have h1_z : 1 / (z : ℝ) ≤ 1 / 10000 := one_div_le_one_div_of_le (by norm_num) hz_ge
    linarith only [h_sub, h1_z]
  have h_log_z_pos : 0 < Real.log (z : ℝ) := by linarith only [h_log_z_lb, hlogD_300]
  have h_log_y1_ub : Real.log ((y_nat + 1 : ℕ) : ℝ) ≤ 1 + (100 / 137 : ℝ) * Real.log D := by
    have h_pow1 : 1 ≤ D ^ (100 / 137 : ℝ) := Real.one_le_rpow hD_gt1.le (by norm_num)
    have h_ub : ((y_nat + 1 : ℕ) : ℝ) ≤ 2 * D ^ (100 / 137 : ℝ) := by
      have hfl : (y_nat : ℝ) ≤ D ^ (100 / 137 : ℝ) := Nat.floor_le (by positivity)
      push_cast; linarith only [hfl, h_pow1]
    have h_pos : (0 : ℝ) < ((y_nat + 1 : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_log h_pos h_ub
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hD_pos] at h1
    linarith only [h1, Real.log_two_lt_d9]
  have h_ratio_le3 : Real.log ((y_nat + 1 : ℕ) : ℝ) / Real.log (z : ℝ) ≤ 3 := by
    rw [div_le_iff₀ h_log_z_pos]; linarith only [h_log_y1_ub, h_log_z_lb, hlogD_300]
  have h_log_pos : 0 < Real.log ((y_nat + 1 : ℕ) : ℝ) := by
    have h_lt : (1 : ℕ) < y_nat + 1 := by omega
    exact Real.log_pos (by exact_mod_cast h_lt)
  have h_log_ratio_le : Real.log (Real.log ((y_nat + 1 : ℕ) : ℝ) / Real.log (z : ℝ)) ≤ Real.log 3 :=
    Real.log_le_log (div_pos h_log_pos h_log_z_pos) h_ratio_le3
  have h_C_le : C / Real.log (z : ℝ) ≤ 1 / 10000 := by
    rw [div_le_iff₀ h_log_z_pos]
    have h1 : (4 * C) ≤ (1 / 10000 : ℝ) * ((1 / 4 : ℝ) * Real.log D - 1 / 10000) := by
      linarith only [hlogD_big, hC_pos]
    nlinarith only [h_log_z_lb, hlogD_300, hlogD_big, hC_pos]
  linarith only [h_mert, h_log_ratio_le, h_C_le, Real.log_three_lt_d9]

/-! ### Section 3: Product-Sieve Main-Term Evaluation & Richert Bracket Net Margin -/

private lemma exp_neg_ge80_le : Real.exp (-(80 : ℝ)) ≤ (1 / 1000 : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have h10 : (1024 : ℝ) ≤ Real.exp (10 : ℝ) := by
    have h_nat : (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 := by norm_num
    rw [h_nat, Real.exp_nat_mul]
    exact (by norm_num : (1024 : ℝ) = 2 ^ 10) ▸ pow_le_pow_left₀ (by norm_num) h2 10
  have h80 : (1024 : ℝ) ≤ Real.exp (80 : ℝ) :=
    h10.trans (Real.exp_le_exp.mpr (by norm_num))
  rw [Real.exp_neg]
  calc (Real.exp (80 : ℝ))⁻¹ ≤ (1024 : ℝ)⁻¹ := inv_anti₀ (by positivity) h80
    _ ≤ 1 / 1000 := by norm_num

private lemma p2_lower_main_term_bound {η D_lo D_hi : ℝ} {E : ℕ → ℝ} {z₀ z : ℕ}
    (_hη_le : η ≤ 1 / 10000) (hz₀_2 : 2 ≤ z₀) (hz₀z : z₀ ≤ z)
    (hD_lo1 : 1 ≤ D_lo) (hz₀D_lo : (z₀ : ℝ) ^ 2 ≤ D_lo)
    (hD_hi1 : 1 ≤ D_hi)
    (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    (hE_Dhi : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ D_hi)
    (hs_lo : 40 ≤ Real.log D_lo / Real.log (z₀ : ℝ))
    (hσ₀ : 40000 / 10001 ≤ Real.log D_hi / ((1 + η) * Real.log (z : ℝ)))
    (h_lo_L : mertensProd z₀ * (riPhiLower (Real.log D_lo / Real.log (z₀ : ℝ)) - 1 / 10000) ≤
      riMainLower D_lo z₀)
    (h_lo_U : riMainUpper D_lo z₀ ≤
      mertensProd z₀ * (riPhiUpper (Real.log D_lo / Real.log (z₀ : ℝ)) + 1 / 10000))
    (h_hi_L : (∏ p ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / (p : ℝ))) *
        (riPhiLower (Real.log D_hi / ((1 + η) * Real.log (z : ℝ))) - 1 / 10000) ≤
      riBoxRoughMainLower D_hi E z₀ z)
    (h_hi_U : riBoxRoughMainUpper D_hi E z₀ z ≤
      (∏ p ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / (p : ℝ))) *
        (riPhiUpper (Real.log D_hi / ((1 + η) * Real.log (z : ℝ))) + 1 / 10000)) :
    mertensProd z * (riM / 4) * (Real.log 3 - 13 / 1000 - 20 / 10000) ≤
      riMainLower D_lo z₀ * riBoxRoughMainUpper D_hi E z₀ z +
        riMainUpper D_lo z₀ * riBoxRoughMainLower D_hi E z₀ z -
        riMainUpper D_lo z₀ * riBoxRoughMainUpper D_hi E z₀ z := by
  let V_lo := mertensProd z₀
  let V_r := ∏ p ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / (p : ℝ))
  let V_z := mertensProd z
  have hV_lo_pos : 0 < V_lo := mertensProd_pos_buchstab_and_ri_sandwich.1 z₀
  have hV_z_pos : 0 < V_z := mertensProd_pos_buchstab_and_ri_sandwich.1 z
  have hV_prod : V_r * V_lo = V_z := by
    dsimp [V_r, V_lo, V_z, mertensProd]
    exact Finset.prod_sdiff (Nat.primesBelow_mono hz₀z)
  have hV_r_pos : 0 < V_r := by
    nlinarith only [hV_lo_pos, hV_z_pos, hV_prod]
  have hz₀D_lo1 : (z₀ : ℝ) ≤ D_lo := by
    have hz₀_ge1 : (1 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ z₀)
    have h_sq : (z₀ : ℝ) ≤ (z₀ : ℝ) ^ 2 := by nlinarith only [hz₀_ge1]
    exact h_sq.trans hz₀D_lo
  have h_sand_lo := mertensProd_pos_buchstab_and_ri_sandwich.2.2 hD_lo1 hz₀D_lo1
  have h_sand_hi := (riBoxRough_siftedCount_bounds_and_recursion hD_hi1 hE_ge hz₀_2 hz₀z hE_Dhi).2.2.2
  have h_phi_lo_ge : 1 - 1 / 10000 ≤ riPhiLower (Real.log D_lo / Real.log (z₀ : ℝ)) := by
    unfold riPhiLower
    split_ifs with h
    · exfalso; linarith only [h, hs_lo]
    · have h_arg : (-(23 / 10 : ℝ) * (Real.log D_lo / Real.log (z₀ : ℝ) - 4)) ≤ -80 := by
        linarith only [hs_lo]
      have h_exp : Real.exp (-(23 / 10 : ℝ) * (Real.log D_lo / Real.log (z₀ : ℝ) - 4)) ≤ 1 / 1000 :=
        (Real.exp_le_exp.mpr h_arg).trans exp_neg_ge80_le
      linarith only [h_exp]
  have h_phi_hi_le : riPhiUpper (Real.log D_lo / Real.log (z₀ : ℝ)) ≤ 1 + 1 / 10000 := by
    unfold riPhiUpper
    split_ifs with h1 h2
    · exfalso; linarith only [h1, hs_lo]
    · exfalso; linarith only [h2, hs_lo]
    · have h_arg : (-(23 / 10 : ℝ) * (Real.log D_lo / Real.log (z₀ : ℝ) - 4)) ≤ -80 := by
        linarith only [hs_lo]
      have h_exp : Real.exp (-(23 / 10 : ℝ) * (Real.log D_lo / Real.log (z₀ : ℝ) - 4)) ≤ 1 / 1000 :=
        (Real.exp_le_exp.mpr h_arg).trans exp_neg_ge80_le
      linarith only [h_exp]
  have hL_lo_lb : V_lo * (1 - 2 / 10000) ≤ riMainLower D_lo z₀ := by
    have h1 : V_lo * (1 - 2 / 10000) ≤ V_lo * (riPhiLower (Real.log D_lo / Real.log (z₀ : ℝ)) - 1 / 10000) :=
      mul_le_mul_of_nonneg_left (by linarith only [h_phi_lo_ge]) hV_lo_pos.le
    exact h1.trans h_lo_L
  have hU_lo_ub : riMainUpper D_lo z₀ ≤ V_lo * (1 + 2 / 10000) := by
    have h1 : V_lo * (riPhiUpper (Real.log D_lo / Real.log (z₀ : ℝ)) + 1 / 10000) ≤ V_lo * (1 + 2 / 10000) :=
      mul_le_mul_of_nonneg_left (by linarith only [h_phi_hi_le]) hV_lo_pos.le
    exact h_lo_U.trans h1
  have h_phiU_σ0 : riPhiUpper (Real.log D_hi / ((1 + η) * Real.log (z : ℝ))) ≤ 2 := by
    have h_anti := riPhi_continuous_mono_and_range.2.1
    have h1 : riPhiUpper (Real.log D_hi / ((1 + η) * Real.log (z : ℝ))) ≤ riPhiUpper 3 :=
      h_anti (Set.mem_Ici.mpr (by norm_num : (1 : ℝ) ≤ 3))
        (Set.mem_Ici.mpr (by linarith only [hσ₀])) (by linarith only [hσ₀])
    have h3 : riPhiUpper 3 = riM / 3 := by
      unfold riPhiUpper
      simp only [le_refl, ↓reduceIte]
    have hM : riM ≤ 360 / 100 := riM_and_riDeltaL_bounds.2.1
    linarith only [h1, h3, hM]
  have hU_hi_ub : riBoxRoughMainUpper D_hi E z₀ z ≤ 3 * V_r := by
    have h1 : V_r * (riPhiUpper (Real.log D_hi / ((1 + η) * Real.log (z : ℝ))) + 1 / 10000) ≤
        V_r * (2 + 1 / 10000) :=
      mul_le_mul_of_nonneg_left (by linarith only [h_phiU_σ0]) hV_r_pos.le
    have h2 : V_r * (2 + 1 / 10000) ≤ 3 * V_r := by linarith only [hV_r_pos]
    exact (h_hi_U.trans h1).trans h2
  have h_phiL_σ0 :
      (riM / 4) * (Real.log 3 - 13 / 1000 - 2 / 10000) ≤
        riPhiLower (Real.log D_hi / ((1 + η) * Real.log (z : ℝ))) := by
    let σ_min : ℝ := 40000 / 10001
    have h_mono := riPhi_continuous_mono_and_range.2.2.2.2.1
    have h_m : riPhiLower σ_min ≤ riPhiLower (Real.log D_hi / ((1 + η) * Real.log (z : ℝ))) :=
      h_mono (Set.mem_Ici.mpr (by norm_num : (2 : ℝ) ≤ σ_min))
        (Set.mem_Ici.mpr (by linarith only [hσ₀])) hσ₀
    have h_eq : riPhiLower σ_min = (riM * Real.log (σ_min - 1) - riDeltaL) / σ_min := by
      unfold riPhiLower
      split_ifs with h
      · rfl
      · exfalso; exact h (by norm_num [σ_min])
    have h_log_diff : Real.log 3 - 2 / 10000 ≤ Real.log (σ_min - 1) := by
      have h_mul : σ_min - 1 = 3 * (29999 / 30003 : ℝ) := by dsimp [σ_min]; norm_num
      rw [h_mul, Real.log_mul (by norm_num) (by norm_num)]
      have h_inv : Real.log (29999 / 30003 : ℝ) = -Real.log (30003 / 29999 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      have h_le : Real.log (30003 / 29999 : ℝ) ≤ 30003 / 29999 - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      linarith only [h_inv, h_le]
    have hM_lo := riM_and_riDeltaL_bounds.1
    have hdL_hi := riM_and_riDeltaL_bounds.2.2.2.1
    have hdL_div := riM_and_riDeltaL_bounds.2.2.2.2.1
    have h_num_pos : 0 ≤ riM * Real.log (σ_min - 1) - riDeltaL := by
      have h_l3 : (1 : ℝ) ≤ Real.log 3 := by linarith only [Real.log_three_gt_d9]
      have h_log_pos : (9 / 10 : ℝ) ≤ Real.log (σ_min - 1) := by linarith only [h_log_diff, h_l3]
      have h_mul : (3 : ℝ) ≤ riM * Real.log (σ_min - 1) :=
        (by norm_num : (3 : ℝ) ≤ (358 / 100 : ℝ) * (9 / 10 : ℝ)).trans
          (mul_le_mul hM_lo h_log_pos (by norm_num) (by linarith only [hM_lo]))
      linarith only [h_mul, hdL_hi]
    have h_div_4 : (riM * Real.log (σ_min - 1) - riDeltaL) / 4 ≤
        (riM * Real.log (σ_min - 1) - riDeltaL) / σ_min :=
      div_le_div_of_nonneg_left h_num_pos (by norm_num [σ_min]) (by norm_num [σ_min])
    have h_div_dL : riDeltaL ≤ riM * (13 / 1000 : ℝ) := by
      rw [div_le_iff₀ (by linarith only [hM_lo])] at hdL_div
      linarith only [hdL_div]
    have h_num_lb : riM * (Real.log 3 - 13 / 1000 - 2 / 10000) ≤
        riM * Real.log (σ_min - 1) - riDeltaL := by
      have h1 : riM * (Real.log 3 - 2 / 10000) ≤ riM * Real.log (σ_min - 1) :=
        mul_le_mul_of_nonneg_left h_log_diff (by linarith only [hM_lo])
      linarith only [h1, h_div_dL]
    have h_final : (riM / 4) * (Real.log 3 - 13 / 1000 - 2 / 10000) ≤
        (riM * Real.log (σ_min - 1) - riDeltaL) / 4 := by
      linarith only [h_num_lb]
    linarith only [h_m, h_eq, h_div_4, h_final]
  have hL_hi_pos : 0 ≤ riBoxRoughMainLower D_hi E z₀ z := by
    have hM_lo := riM_and_riDeltaL_bounds.1
    have h_l3 : (109 / 100 : ℝ) ≤ Real.log 3 := by linarith only [Real.log_three_gt_d9]
    have h1 : (1 / 2 : ℝ) ≤ riPhiLower (Real.log D_hi / ((1 + η) * Real.log (z : ℝ))) - 1 / 10000 := by
      nlinarith only [h_phiL_σ0, hM_lo, h_l3]
    have h2 : 0 ≤ V_r * (riPhiLower (Real.log D_hi / ((1 + η) * Real.log (z : ℝ))) - 1 / 10000) :=
      mul_nonneg hV_r_pos.le (by linarith only [h1])
    exact h2.trans h_hi_L
  have h_id :
      riMainLower D_lo z₀ * riBoxRoughMainUpper D_hi E z₀ z +
          riMainUpper D_lo z₀ * riBoxRoughMainLower D_hi E z₀ z -
          riMainUpper D_lo z₀ * riBoxRoughMainUpper D_hi E z₀ z =
        riMainUpper D_lo z₀ * riBoxRoughMainLower D_hi E z₀ z -
          (riMainUpper D_lo z₀ - riMainLower D_lo z₀) * riBoxRoughMainUpper D_hi E z₀ z := by ring
  have h_term1 :
      V_z * ((riM / 4) * (Real.log 3 - 13 / 1000 - 2 / 10000) - 1 / 10000) ≤
        riMainUpper D_lo z₀ * riBoxRoughMainLower D_hi E z₀ z := by
    have h1 : V_lo * riBoxRoughMainLower D_hi E z₀ z ≤
        riMainUpper D_lo z₀ * riBoxRoughMainLower D_hi E z₀ z :=
      mul_le_mul_of_nonneg_right h_sand_lo.2 hL_hi_pos
    have h2 : V_lo * (V_r * (riPhiLower (Real.log D_hi / ((1 + η) * Real.log (z : ℝ))) - 1 / 10000)) ≤
        V_lo * riBoxRoughMainLower D_hi E z₀ z :=
      mul_le_mul_of_nonneg_left h_hi_L hV_lo_pos.le
    have h3 : V_lo * (V_r * ((riM / 4) * (Real.log 3 - 13 / 1000 - 2 / 10000) - 1 / 10000)) ≤
        V_lo * (V_r * (riPhiLower (Real.log D_hi / ((1 + η) * Real.log (z : ℝ))) - 1 / 10000)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [h_phiL_σ0]) hV_r_pos.le)
        hV_lo_pos.le
    have h_eq : V_lo * (V_r * ((riM / 4) * (Real.log 3 - 13 / 1000 - 2 / 10000) - 1 / 10000)) =
        V_z * ((riM / 4) * (Real.log 3 - 13 / 1000 - 2 / 10000) - 1 / 10000) := by
      rw [← hV_prod]; ring
    linarith only [h1, h2, h3, h_eq]
  have h_term2 :
      (riMainUpper D_lo z₀ - riMainLower D_lo z₀) * riBoxRoughMainUpper D_hi E z₀ z ≤
        V_z * (12 / 10000 : ℝ) := by
    have hdiff_nn : 0 ≤ riMainUpper D_lo z₀ - riMainLower D_lo z₀ := by
      linarith only [h_sand_lo.1, h_sand_lo.2]
    have hdiff_ub : riMainUpper D_lo z₀ - riMainLower D_lo z₀ ≤ V_lo * (4 / 10000 : ℝ) := by
      linarith only [hL_lo_lb, hU_lo_ub]
    have hU_hi_nn : 0 ≤ riBoxRoughMainUpper D_hi E z₀ z := by
      linarith only [h_sand_hi.2, hV_r_pos]
    calc (riMainUpper D_lo z₀ - riMainLower D_lo z₀) * riBoxRoughMainUpper D_hi E z₀ z
        ≤ (V_lo * (4 / 10000 : ℝ)) * (3 * V_r) :=
          mul_le_mul hdiff_ub hU_hi_ub hU_hi_nn (by positivity)
      _ = V_z * (12 / 10000 : ℝ) := by rw [← hV_prod]; ring
  have hM_lo := riM_and_riDeltaL_bounds.1
  have h_13 : (13 / 10000 : ℝ) ≤ (riM / 4) * (18 / 10000 : ℝ) := by nlinarith only [hM_lo]
  have h_fin : V_z * (riM / 4) * (Real.log 3 - 13 / 1000 - 20 / 10000) ≤
      V_z * ((riM / 4) * (Real.log 3 - 13 / 1000 - 2 / 10000) - 1 / 10000) - V_z * (12 / 10000 : ℝ) := by
    have h1 : V_z * (13 / 10000 : ℝ) ≤ V_z * ((riM / 4) * (18 / 10000 : ℝ)) :=
      mul_le_mul_of_nonneg_left h_13 hV_z_pos.le
    linarith only [h1]
  linarith only [h_id, h_term1, h_term2, h_fin]

private lemma p2_shell_main_term_bound {η D_lo D_hi : ℝ} {E : ℕ → ℝ} {z₀ z P_lo P_hi y_nat : ℕ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 10000)
    (hz_ge2 : 2 ≤ z) (hz₀z : z₀ ≤ z) (hzP : z ≤ P_lo)
    (hP_hi_le : P_hi ≤ y_nat + 1) (hy_ub : (y_nat : ℝ) ≤ D_hi ^ (100 / 137 : ℝ))
    (hD_lo1 : 1 ≤ D_lo) (hz₀D_lo : (z₀ : ℝ) ^ 2 ≤ D_lo)
    (hD_hi_gt1 : 1 < D_hi)
    (h_z_lb : (1 / 2 : ℝ) * D_hi ^ (1 / 4 : ℝ) ≤ (z : ℝ))
    (h_z_ub : (z : ℝ) ≤ D_hi ^ (1 / 4 : ℝ))
    (h_log2_D : 10000 * (137 / 37 : ℝ) * Real.log 2 ≤ Real.log D_hi)
    (h_log2_η : Real.log 2 ≤ (η / (4 * (1 + η))) * Real.log D_hi)
    (hs_lo : 40 ≤ Real.log D_lo / Real.log (z₀ : ℝ))
    (h_lo_U : riMainUpper D_lo z₀ ≤
      mertensProd z₀ * (riPhiUpper (Real.log D_lo / Real.log (z₀ : ℝ)) + 1 / 10000))
    (h_hi_U_P : let D_P := D_hi / (2 * (P_lo : ℝ))
      riBoxRoughMainUpper D_P E z₀ z ≤
        (∏ q ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / (q : ℝ))) *
          (riPhiUpper (Real.log D_P / ((1 + η) * Real.log (z : ℝ))) + 1 / 10000)) :
    let y : ℝ := D_hi ^ (100 / 137 : ℝ)
    let D_P : ℝ := D_hi / (2 * (P_lo : ℝ))
    ∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
        (1 - Real.log (p : ℝ) / Real.log y) *
          (riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z / (p : ℝ)) ≤
      mertensProd z * ∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
        ((riM / 4) * (10006 / 10000 : ℝ) *
            (p2Integrand (Real.log (p : ℝ) / Real.log D_hi) * (1 / (p : ℝ))) +
          (2 / 10000 : ℝ) * (1 / (p : ℝ))) := by
  intro y D_P
  by_cases h_sub_empty : (P_hi.primesBelow \ P_lo.primesBelow).Nonempty
  · obtain ⟨p₀, hp₀⟩ := h_sub_empty
    have hp₀_mem := Finset.mem_sdiff.mp hp₀
    have hp₀_lt : p₀ < P_hi := (Nat.mem_primesBelow.mp hp₀_mem.1).1
    have hp₀_pr := (Nat.mem_primesBelow.mp hp₀_mem.1).2
    have hD_hi_pos : 0 < D_hi := by linarith only [hD_hi_gt1]
    have hlogD_pos : 0 < Real.log D_hi := Real.log_pos hD_hi_gt1
    have hlogy_eq : Real.log y = (100 / 137 : ℝ) * Real.log D_hi := by
      dsimp [y]; exact Real.log_rpow hD_hi_pos _
    have h_z_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have h_z_ge2 : 2 ≤ z := hz_ge2
    have h_z_gt1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 1 < z)
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos h_z_gt1
    have hlogz_ub : Real.log (z : ℝ) ≤ (1 / 4 : ℝ) * Real.log D_hi := by
      calc Real.log (z : ℝ) ≤ Real.log (D_hi ^ (1 / 4 : ℝ)) := Real.log_le_log h_z_pos h_z_ub
        _ = (1 / 4 : ℝ) * Real.log D_hi := Real.log_rpow hD_hi_pos _
    have hlogz_lb : (1 / 4 : ℝ) * Real.log D_hi - Real.log 2 ≤ Real.log (z : ℝ) := by
      have h1 : Real.log ((1 / 2 : ℝ) * D_hi ^ (1 / 4 : ℝ)) ≤ Real.log (z : ℝ) :=
        Real.log_le_log (by positivity) h_z_lb
      rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv,
        Real.log_rpow hD_hi_pos] at h1
      linarith only [h1]
    have hP_lo_pos : (0 : ℝ) < (P_lo : ℝ) := by
      have : 0 < z := by omega
      exact_mod_cast lt_of_lt_of_le this hzP
    have hD_P_pos : 0 < D_P := by dsimp [D_P]; positivity
    have h_DP_ub_34 : D_P ≤ D_hi ^ (3 / 4 : ℝ) := by
      have h1 : D_hi ^ (1 / 4 : ℝ) ≤ 2 * (P_lo : ℝ) := by
        have hzP_r : (z : ℝ) ≤ (P_lo : ℝ) := by exact_mod_cast hzP
        linarith only [h_z_lb, hzP_r]
      dsimp [D_P]
      rw [div_le_iff₀ (by positivity)]
      calc D_hi = D_hi ^ (3 / 4 : ℝ) * D_hi ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_add hD_hi_pos]; norm_num
        _ ≤ D_hi ^ (3 / 4 : ℝ) * (2 * (P_lo : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
    have h_σP_le3 : Real.log D_P / ((1 + η) * Real.log (z : ℝ)) ≤ 3 := by
      have h_num : Real.log D_P ≤ (3 / 4 : ℝ) * Real.log D_hi := by
        calc Real.log D_P ≤ Real.log (D_hi ^ (3 / 4 : ℝ)) := Real.log_le_log hD_P_pos h_DP_ub_34
          _ = (3 / 4 : ℝ) * Real.log D_hi := Real.log_rpow hD_hi_pos _
      have h_den : (1 / 4 : ℝ) * Real.log D_hi ≤ (1 + η) * Real.log (z : ℝ) := by
        have h1 : (1 + η) * ((1 / 4 : ℝ) * Real.log D_hi - Real.log 2) ≤ (1 + η) * Real.log (z : ℝ) :=
          mul_le_mul_of_nonneg_left hlogz_lb (by linarith only [hη_pos])
        have h2 : (1 + η) * Real.log 2 ≤ (η / 4 : ℝ) * Real.log D_hi := by
          have h1η : 0 < 1 + η := by linarith only [hη_pos]
          have h := mul_le_mul_of_nonneg_left h_log2_η h1η.le
          have h_eq : (1 + η) * ((η / (4 * (1 + η))) * Real.log D_hi) = (η / 4 : ℝ) * Real.log D_hi := by
            field_simp [h1η.ne']
          linarith only [h, h_eq]
        nlinarith only [h1, h2]
      rw [div_le_iff₀ (mul_pos (by linarith only [hη_pos]) hlogz_pos)]
      linarith only [h_num, h_den]
    let V_lo := mertensProd z₀
    let V_r := ∏ q ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / (q : ℝ))
    let V_z := mertensProd z
    have hV_lo_pos : 0 < V_lo := mertensProd_pos_buchstab_and_ri_sandwich.1 z₀
    have hV_z_pos : 0 < V_z := mertensProd_pos_buchstab_and_ri_sandwich.1 z
    have hV_prod : V_r * V_lo = V_z := by
      dsimp [V_r, V_lo, V_z, mertensProd]
      exact Finset.prod_sdiff (Nat.primesBelow_mono hz₀z)
    have hV_r_pos : 0 < V_r := by nlinarith only [hV_lo_pos, hV_z_pos, hV_prod]
    have h_phi_lo_le : riPhiUpper (Real.log D_lo / Real.log (z₀ : ℝ)) ≤ 1 + 1 / 10000 := by
      unfold riPhiUpper
      split_ifs with h1 h2
      · exfalso; linarith only [h1, hs_lo]
      · exfalso; linarith only [h2, hs_lo]
      · have h_arg : (-(23 / 10 : ℝ) * (Real.log D_lo / Real.log (z₀ : ℝ) - 4)) ≤ -80 := by
          linarith only [hs_lo]
        have h_exp : Real.exp (-(23 / 10 : ℝ) * (Real.log D_lo / Real.log (z₀ : ℝ) - 4)) ≤ 1 / 1000 :=
          (Real.exp_le_exp.mpr h_arg).trans exp_neg_ge80_le
        linarith only [h_exp]
    have hU_lo_ub : riMainUpper D_lo z₀ ≤ V_lo * (1 + 2 / 10000) := by
      have h1 : V_lo * (riPhiUpper (Real.log D_lo / Real.log (z₀ : ℝ)) + 1 / 10000) ≤
          V_lo * (1 + 2 / 10000) :=
        mul_le_mul_of_nonneg_left (by linarith only [h_phi_lo_le]) hV_lo_pos.le
      exact h_lo_U.trans h1
    have hU_lo_nn : 0 ≤ riMainUpper D_lo z₀ := by
      have hz₀D_lo1 : (z₀ : ℝ) ≤ D_lo := by
        have hz₀_ge1 : (1 : ℝ) ≤ (z₀ : ℝ) := by
          have hz₀1_le : 1 ≤ z₀ := by
            by_contra hlt
            have hz₀0 : z₀ = 0 := by omega
            subst hz₀0
            have h_div0 : Real.log D_lo / Real.log ((0 : ℕ) : ℝ) = 0 := by simp
            linarith only [hs_lo, h_div0]
          exact_mod_cast hz₀1_le
        exact (by nlinarith only [hz₀_ge1] : (z₀ : ℝ) ≤ (z₀ : ℝ) ^ 2).trans hz₀D_lo
      exact le_trans hV_lo_pos.le (mertensProd_pos_buchstab_and_ri_sandwich.2.2 hD_lo1 hz₀D_lo1).2
    have hM_pos : 0 < riM := by linarith only [riM_and_riDeltaL_bounds.1]
    have h_phiP_eq : riPhiUpper (Real.log D_P / ((1 + η) * Real.log (z : ℝ))) =
        riM / (Real.log D_P / ((1 + η) * Real.log (z : ℝ))) := by
      unfold riPhiUpper
      split_ifs with h
      · rfl
      · exfalso; exact h h_σP_le3
    have h_p_term_ub : ∀ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
        (1 - Real.log (p : ℝ) / Real.log y) *
            (riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z / (p : ℝ)) ≤
          V_z * ((riM / 4) * (10006 / 10000 : ℝ) *
              (p2Integrand (Real.log (p : ℝ) / Real.log D_hi) * (1 / (p : ℝ))) +
            (2 / 10000 : ℝ) * (1 / (p : ℝ))) := by
      intro p hp
      have hp_mem := Finset.mem_sdiff.mp hp
      have hp_lt_Phi : p < P_hi := (Nat.mem_primesBelow.mp hp_mem.1).1
      have hp_pr := (Nat.mem_primesBelow.mp hp_mem.1).2
      have hp_ge_Plo : P_lo ≤ p := by
        by_contra hlt; exact hp_mem.2 (Nat.mem_primesBelow.mpr ⟨lt_of_not_ge hlt, hp_pr⟩)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hp_le_y : (p : ℝ) ≤ y := by
        have hp_le_ynat : p ≤ y_nat := Nat.lt_succ_iff.mp (lt_of_lt_of_le hp_lt_Phi hP_hi_le)
        exact (by exact_mod_cast hp_le_ynat : (p : ℝ) ≤ (y_nat : ℝ)).trans hy_ub
      have htp_le : Real.log (p : ℝ) / Real.log D_hi ≤ 100 / 137 := by
        rw [div_le_iff₀ hlogD_pos]
        calc Real.log (p : ℝ) ≤ Real.log y := Real.log_le_log hp_pos hp_le_y
          _ = (100 / 137 : ℝ) * Real.log D_hi := hlogy_eq
      have h_1t_pos : 0 < 1 - Real.log (p : ℝ) / Real.log D_hi := by linarith only [htp_le]
      have h_wt_eq : 1 - Real.log (p : ℝ) / Real.log y =
          1 - (137 / 100 : ℝ) * (Real.log (p : ℝ) / Real.log D_hi) := by
        rw [hlogy_eq]; field_simp [hlogD_pos.ne']
      have h_wt_nn : 0 ≤ 1 - Real.log (p : ℝ) / Real.log y := by
        rw [h_wt_eq]; linarith only [htp_le]
      have h_wt_le1 : 1 - Real.log (p : ℝ) / Real.log y ≤ 1 := by
        have h_lp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
        have hlogD_pos : 0 < Real.log D_hi := Real.log_pos hD_hi_gt1
        have hlogy_pos : 0 < Real.log y := by rw [hlogy_eq]; positivity
        have : 0 ≤ Real.log (p : ℝ) / Real.log y := div_nonneg h_lp_nn hlogy_pos.le
        linarith only [this]
      have h_DP_ge_p : D_hi / (2 * (p : ℝ)) ≤ D_P := by
        dsimp [D_P]
        exact div_le_div_of_nonneg_left hD_hi_pos.le (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hp_ge_Plo) (by norm_num))
      have h_logDP_lb : Real.log D_hi * (1 - Real.log (p : ℝ) / Real.log D_hi) - Real.log 2 ≤
          Real.log D_P := by
        have h1 : Real.log (D_hi / (2 * (p : ℝ))) ≤ Real.log D_P :=
          Real.log_le_log (by positivity) h_DP_ge_p
        rw [Real.log_div hD_hi_pos.ne' (by positivity), Real.log_mul (by norm_num) hp_pos.ne'] at h1
        have h_eq : Real.log D_hi - (Real.log 2 + Real.log (p : ℝ)) =
            Real.log D_hi * (1 - Real.log (p : ℝ) / Real.log D_hi) - Real.log 2 := by
          field_simp [hlogD_pos.ne']; ring
        linarith only [h1, h_eq]
      have h_1t_ge37 : (37 / 137 : ℝ) ≤ 1 - Real.log (p : ℝ) / Real.log D_hi := by
        linarith only [htp_le]
      have h_log2_term : Real.log 2 ≤ (1 / 10000 : ℝ) * (Real.log D_hi * (1 - Real.log (p : ℝ) / Real.log D_hi)) := by
        have h1 : (10000 : ℝ) * Real.log 2 ≤ Real.log D_hi * (37 / 137 : ℝ) := by
          have h := mul_le_mul_of_nonneg_right h_log2_D (by norm_num : (0 : ℝ) ≤ 37 / 137)
          linarith only [h]
        have h2 : Real.log D_hi * (37 / 137 : ℝ) ≤ Real.log D_hi * (1 - Real.log (p : ℝ) / Real.log D_hi) :=
          mul_le_mul_of_nonneg_left h_1t_ge37 hlogD_pos.le
        linarith only [h1, h2]
      have h_logDP_lb2 : (9999 / 10000 : ℝ) * Real.log D_hi * (1 - Real.log (p : ℝ) / Real.log D_hi) ≤
          Real.log D_P := by
        linarith only [h_logDP_lb, h_log2_term]
      have h_den_ub : (1 + η) * Real.log (z : ℝ) ≤ (10001 / 40000 : ℝ) * Real.log D_hi := by
        have h1 : (1 + η) * Real.log (z : ℝ) ≤ (1 + 1 / 10000 : ℝ) * ((1 / 4 : ℝ) * Real.log D_hi) :=
          mul_le_mul (by linarith only [hη_le]) hlogz_ub hlogz_pos.le (by norm_num)
        linarith only [h1]
      have h_σP_lb : (39996 / 10001 : ℝ) * (1 - Real.log (p : ℝ) / Real.log D_hi) ≤
          Real.log D_P / ((1 + η) * Real.log (z : ℝ)) := by
        rw [le_div_iff₀ (mul_pos (by linarith only [hη_pos]) hlogz_pos)]
        have h1 : (39996 / 10001 : ℝ) * (1 - Real.log (p : ℝ) / Real.log D_hi) * ((1 + η) * Real.log (z : ℝ)) ≤
            (39996 / 10001 : ℝ) * (1 - Real.log (p : ℝ) / Real.log D_hi) * ((10001 / 40000 : ℝ) * Real.log D_hi) :=
          mul_le_mul_of_nonneg_left h_den_ub (mul_nonneg (by norm_num) h_1t_pos.le)
        have h2 : (39996 / 10001 : ℝ) * (1 - Real.log (p : ℝ) / Real.log D_hi) * ((10001 / 40000 : ℝ) * Real.log D_hi) =
            (9999 / 10000 : ℝ) * Real.log D_hi * (1 - Real.log (p : ℝ) / Real.log D_hi) := by ring
        linarith only [h1, h2, h_logDP_lb2]
      have h_phiP_ub :
          riPhiUpper (Real.log D_P / ((1 + η) * Real.log (z : ℝ))) ≤
            (riM / 4) * (10003 / 10000 : ℝ) / (1 - Real.log (p : ℝ) / Real.log D_hi) := by
        rw [h_phiP_eq]
        have h1 : riM / (Real.log D_P / ((1 + η) * Real.log (z : ℝ))) ≤
            riM / ((39996 / 10001 : ℝ) * (1 - Real.log (p : ℝ) / Real.log D_hi)) :=
          div_le_div_of_nonneg_left hM_pos.le (mul_pos (by norm_num) h_1t_pos) h_σP_lb
        have h2 : riM / ((39996 / 10001 : ℝ) * (1 - Real.log (p : ℝ) / Real.log D_hi)) ≤
            (riM / 4) * (10003 / 10000 : ℝ) / (1 - Real.log (p : ℝ) / Real.log D_hi) := by
          rw [div_le_div_iff₀ (mul_pos (by norm_num) h_1t_pos) h_1t_pos]
          have h_m1t : 0 ≤ riM * (1 - Real.log (p : ℝ) / Real.log D_hi) := mul_nonneg hM_pos.le h_1t_pos.le
          nlinarith only [h_m1t]
        exact h1.trans h2
      have h_prod_ub :
          riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z ≤
            V_z * ((riM / 4) * (10006 / 10000 : ℝ) / (1 - Real.log (p : ℝ) / Real.log D_hi) +
              2 / 10000) := by
        have h_rhs_nn : 0 ≤ V_z * ((riM / 4) * (10006 / 10000 : ℝ) / (1 - Real.log (p : ℝ) / Real.log D_hi) +
            2 / 10000) := by
          exact mul_nonneg hV_z_pos.le (add_nonneg (div_nonneg (by positivity) h_1t_pos.le) (by norm_num))
        by_cases h_neg : riBoxRoughMainUpper D_P E z₀ z ≤ 0
        · have h_lhs_le0 : riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hU_lo_nn h_neg
          exact h_lhs_le0.trans h_rhs_nn
        · have h_hi_nn : 0 ≤ riBoxRoughMainUpper D_P E z₀ z := le_of_not_ge h_neg
          have h_hi_ub : riBoxRoughMainUpper D_P E z₀ z ≤
              V_r * ((riM / 4) * (10003 / 10000 : ℝ) / (1 - Real.log (p : ℝ) / Real.log D_hi) + 1 / 10000) :=
            h_hi_U_P.trans (mul_le_mul_of_nonneg_left (by linarith only [h_phiP_ub]) hV_r_pos.le)
          calc riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z
              ≤ (V_lo * (1 + 2 / 10000)) *
                  (V_r * ((riM / 4) * (10003 / 10000 : ℝ) / (1 - Real.log (p : ℝ) / Real.log D_hi) + 1 / 10000)) :=
                mul_le_mul hU_lo_ub h_hi_ub h_hi_nn (by positivity)
            _ = V_z * ((1 + 2 / 10000) * ((riM / 4) * (10003 / 10000 : ℝ) / (1 - Real.log (p : ℝ) / Real.log D_hi) + 1 / 10000)) := by
                rw [← hV_prod]; ring
            _ ≤ V_z * ((riM / 4) * (10006 / 10000 : ℝ) / (1 - Real.log (p : ℝ) / Real.log D_hi) + 2 / 10000) := by
                refine mul_le_mul_of_nonneg_left ?_ hV_z_pos.le
                let q := (riM / 4) / (1 - Real.log (p : ℝ) / Real.log D_hi)
                have h_q_nn : 0 ≤ q := div_nonneg (by positivity) h_1t_pos.le
                have h_e1 : (riM / 4) * (10003 / 10000 : ℝ) / (1 - Real.log (p : ℝ) / Real.log D_hi) =
                    q * (10003 / 10000 : ℝ) := by dsimp [q]; ring
                have h_e2 : (riM / 4) * (10006 / 10000 : ℝ) / (1 - Real.log (p : ℝ) / Real.log D_hi) =
                    q * (10006 / 10000 : ℝ) := by dsimp [q]; ring
                rw [h_e1, h_e2]
                linarith only [h_q_nn]
      have h_div_p :
          riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z / (p : ℝ) ≤
            V_z * ((riM / 4) * (10006 / 10000 : ℝ) / (1 - Real.log (p : ℝ) / Real.log D_hi) * (1 / (p : ℝ)) +
              (2 / 10000 : ℝ) * (1 / (p : ℝ))) := by
        have h1 := div_le_div_of_nonneg_right h_prod_ub hp_pos.le
        have h_eq : V_z * ((riM / 4) * (10006 / 10000 : ℝ) / (1 - Real.log (p : ℝ) / Real.log D_hi) + 2 / 10000) / (p : ℝ) =
            V_z * ((riM / 4) * (10006 / 10000 : ℝ) / (1 - Real.log (p : ℝ) / Real.log D_hi) * (1 / (p : ℝ)) +
              (2 / 10000 : ℝ) * (1 / (p : ℝ))) := by ring
        linarith only [h1, h_eq]
      have h_mul_wt := mul_le_mul_of_nonneg_left h_div_p h_wt_nn
      have h_wt_id : (1 - Real.log (p : ℝ) / Real.log y) *
            ((riM / 4) * (10006 / 10000 : ℝ) / (1 - Real.log (p : ℝ) / Real.log D_hi) * (1 / (p : ℝ))) =
          (riM / 4) * (10006 / 10000 : ℝ) *
            (p2Integrand (Real.log (p : ℝ) / Real.log D_hi) * (1 / (p : ℝ))) := by
        rw [h_wt_eq]; unfold p2Integrand; ring
      have h_err_wt : (1 - Real.log (p : ℝ) / Real.log y) * ((2 / 10000 : ℝ) * (1 / (p : ℝ))) ≤
          (2 / 10000 : ℝ) * (1 / (p : ℝ)) :=
        mul_le_of_le_one_left (by positivity) h_wt_le1
      have h_split :
          (1 - Real.log (p : ℝ) / Real.log y) *
              (V_z * ((riM / 4) * (10006 / 10000 : ℝ) / (1 - Real.log (p : ℝ) / Real.log D_hi) * (1 / (p : ℝ)) +
                (2 / 10000 : ℝ) * (1 / (p : ℝ)))) =
            V_z * ((1 - Real.log (p : ℝ) / Real.log y) *
                ((riM / 4) * (10006 / 10000 : ℝ) / (1 - Real.log (p : ℝ) / Real.log D_hi) * (1 / (p : ℝ))) +
              (1 - Real.log (p : ℝ) / Real.log y) * ((2 / 10000 : ℝ) * (1 / (p : ℝ)))) := by ring
      have h_fin_ub :
          V_z * ((1 - Real.log (p : ℝ) / Real.log y) *
              ((riM / 4) * (10006 / 10000 : ℝ) / (1 - Real.log (p : ℝ) / Real.log D_hi) * (1 / (p : ℝ))) +
            (1 - Real.log (p : ℝ) / Real.log y) * ((2 / 10000 : ℝ) * (1 / (p : ℝ)))) ≤
          V_z * ((riM / 4) * (10006 / 10000 : ℝ) *
              (p2Integrand (Real.log (p : ℝ) / Real.log D_hi) * (1 / (p : ℝ))) +
            (2 / 10000 : ℝ) * (1 / (p : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hV_z_pos.le
        rw [h_wt_id]
        linarith only [h_err_wt]
      linarith only [h_mul_wt, h_split, h_fin_ub]
    calc ∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
            (1 - Real.log (p : ℝ) / Real.log y) *
              (riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z / (p : ℝ))
        ≤ ∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
            V_z * ((riM / 4) * (10006 / 10000 : ℝ) *
                (p2Integrand (Real.log (p : ℝ) / Real.log D_hi) * (1 / (p : ℝ))) +
              (2 / 10000 : ℝ) * (1 / (p : ℝ))) := Finset.sum_le_sum h_p_term_ub
      _ = V_z * ∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
            ((riM / 4) * (10006 / 10000 : ℝ) *
                (p2Integrand (Real.log (p : ℝ) / Real.log D_hi) * (1 / (p : ℝ))) +
              (2 / 10000 : ℝ) * (1 / (p : ℝ))) := (Finset.mul_sum _ _ _).symm
  · have h_empty : P_hi.primesBelow \ P_lo.primesBelow = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp h_sub_empty
    rw [h_empty, Finset.sum_empty, Finset.sum_empty, mul_zero]

private lemma p2_net_main_term_lower {C η D_lo D_hi : ℝ} {E : ℕ → ℝ} {z₀ z : ℕ}
    (hC_pos : 0 < C)
    (hC : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      |(∑ p ∈ z.primesBelow \ w.primesBelow, (1 / (p : ℝ))) -
          Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))| ≤ C / Real.log (w : ℝ))
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 10000)
    (hz₀_2 : 2 ≤ z₀) (hz₀z : z₀ ≤ z)
    (hD_lo1 : 1 ≤ D_lo) (hz₀D_lo : (z₀ : ℝ) ^ 2 ≤ D_lo)
    (hD_hi_gt1 : 1 < D_hi) (hD_hi_log : max 300 (10000 * 10000 * (16 + 4 * C)) ≤ Real.log D_hi)
    (hz_eq : z = ⌊D_hi ^ (1 / 4 : ℝ)⌋₊)
    (hz_10000 : (10000 : ℝ) ≤ (z : ℝ))
    (h_z_lb : (1 / 2 : ℝ) * D_hi ^ (1 / 4 : ℝ) ≤ (z : ℝ))
    (h_log2_D : 10000 * (137 / 37 : ℝ) * Real.log 2 ≤ Real.log D_hi)
    (h_log2_η : Real.log 2 ≤ (η / (4 * (1 + η))) * Real.log D_hi)
    (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    (hE_Dhi : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ D_hi)
    (hs_lo : 40 ≤ Real.log D_lo / Real.log (z₀ : ℝ))
    (hσ₀ : 40000 / 10001 ≤ Real.log D_hi / ((1 + η) * Real.log (z : ℝ)))
    (h_lo_L : mertensProd z₀ * (riPhiLower (Real.log D_lo / Real.log (z₀ : ℝ)) - 1 / 10000) ≤
      riMainLower D_lo z₀)
    (h_lo_U : riMainUpper D_lo z₀ ≤
      mertensProd z₀ * (riPhiUpper (Real.log D_lo / Real.log (z₀ : ℝ)) + 1 / 10000))
    (h_hi_L : (∏ p ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / (p : ℝ))) *
        (riPhiLower (Real.log D_hi / ((1 + η) * Real.log (z : ℝ))) - 1 / 10000) ≤
      riBoxRoughMainLower D_hi E z₀ z)
    (h_hi_U : riBoxRoughMainUpper D_hi E z₀ z ≤
      (∏ p ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / (p : ℝ))) *
        (riPhiUpper (Real.log D_hi / ((1 + η) * Real.log (z : ℝ))) + 1 / 10000))
    (h_hi_U_shells : ∀ k ∈ Finset.range (Nat.log 2 (⌊D_hi ^ (100 / 137 : ℝ)⌋₊ + 1) + 1),
      let P_lo : ℕ := max z (2 ^ k)
      let P_hi : ℕ := min (2 * 2 ^ k) (⌊D_hi ^ (100 / 137 : ℝ)⌋₊ + 1)
      let D_P : ℝ := D_hi / (2 * (P_lo : ℝ))
      (P_hi.primesBelow \ P_lo.primesBelow).Nonempty →
        riBoxRoughMainUpper D_P E z₀ z ≤
          (∏ q ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / (q : ℝ))) *
            (riPhiUpper (Real.log D_P / ((1 + η) * Real.log (z : ℝ))) + 1 / 10000)) :
    let y : ℝ := D_hi ^ (100 / 137 : ℝ)
    let y_nat : ℕ := ⌊y⌋₊
    (1 / 2000 : ℝ) * mertensProd z ≤
      (riMainLower D_lo z₀ * riBoxRoughMainUpper D_hi E z₀ z +
          riMainUpper D_lo z₀ * riBoxRoughMainLower D_hi E z₀ z -
          riMainUpper D_lo z₀ * riBoxRoughMainUpper D_hi E z₀ z) -
        (1000 / 645 : ℝ) * ∑ k ∈ Finset.range (Nat.log 2 (y_nat + 1) + 1),
          let P_lo : ℕ := max z (2 ^ k)
          let P_hi : ℕ := min (2 * 2 ^ k) (y_nat + 1)
          let D_P : ℝ := D_hi / (2 * (P_lo : ℝ))
          ∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
            (1 - Real.log (p : ℝ) / Real.log y) *
              (riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z / (p : ℝ)) := by
  intro y y_nat
  have hz_ub : (z : ℝ) ≤ D_hi ^ (1 / 4 : ℝ) := hz_eq ▸ Nat.floor_le (by positivity)
  have hy_ub : (y_nat : ℝ) ≤ D_hi ^ (100 / 137 : ℝ) := Nat.floor_le (by positivity)
  have h_low := p2_lower_main_term_bound hη_le hz₀_2 hz₀z hD_lo1 hz₀D_lo hD_hi_gt1.le hE_ge hE_Dhi
    hs_lo hσ₀ h_lo_L h_lo_U h_hi_L h_hi_U
  have h_shell_le : ∀ k ∈ Finset.range (Nat.log 2 (y_nat + 1) + 1),
      (let P_lo : ℕ := max z (2 ^ k)
       let P_hi : ℕ := min (2 * 2 ^ k) (y_nat + 1)
       let D_P : ℝ := D_hi / (2 * (P_lo : ℝ))
       ∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
         (1 - Real.log (p : ℝ) / Real.log y) *
           (riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z / (p : ℝ))) ≤
      mertensProd z * ∑ p ∈ (min (2 * 2 ^ k) (y_nat + 1)).primesBelow \ (max z (2 ^ k)).primesBelow,
        ((riM / 4) * (10006 / 10000 : ℝ) *
            (p2Integrand (Real.log (p : ℝ) / Real.log D_hi) * (1 / (p : ℝ))) +
          (2 / 10000 : ℝ) * (1 / (p : ℝ))) := by
    intro k hk
    by_cases hne : ((min (2 * 2 ^ k) (y_nat + 1)).primesBelow \ (max z (2 ^ k)).primesBelow).Nonempty
    · exact p2_shell_main_term_bound hη_pos hη_le (by omega : 2 ≤ z) hz₀z (le_max_left z (2 ^ k))
        (min_le_right (2 * 2 ^ k) (y_nat + 1)) hy_ub hD_lo1 hz₀D_lo hD_hi_gt1 h_z_lb hz_ub
        h_log2_D h_log2_η hs_lo h_lo_U (h_hi_U_shells k hk hne)
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
      dsimp only
      rw [hempty, Finset.sum_empty, Finset.sum_empty, mul_zero]
  have h_sum_dyad := Finset.sum_le_sum h_shell_le
  rw [← Finset.mul_sum, ← sum_sdiff_eq_sum_dyadic_shells z y_nat] at h_sum_dyad
  let S := (y_nat + 1).primesBelow \ z.primesBelow
  have h_split_S :
      ∑ p ∈ S, ((riM / 4) * (10006 / 10000 : ℝ) *
            (p2Integrand (Real.log (p : ℝ) / Real.log D_hi) * (1 / (p : ℝ))) +
          (2 / 10000 : ℝ) * (1 / (p : ℝ))) =
        (riM / 4) * (10006 / 10000 : ℝ) *
            ∑ p ∈ S, p2Integrand (Real.log (p : ℝ) / Real.log D_hi) * (1 / (p : ℝ)) +
          (2 / 10000 : ℝ) * ∑ p ∈ S, (1 / (p : ℝ)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h_riem := riemann_p2_shell_bound hC_pos hC hD_hi_gt1 hD_hi_log (hz_eq ▸ hz_10000)
  have h_inv2 := p2_prime_inv_sum_le_two hC_pos hC hD_hi_gt1 hD_hi_log (hz_eq ▸ hz_10000)
  rw [← hz_eq] at h_riem h_inv2
  let I_exact : ℝ :=
    (137 / 100 : ℝ) * Real.log ((4 : ℝ) / (137 / 100 : ℝ)) -
      ((137 / 100 : ℝ) - 1) * Real.log (((4 : ℝ) - 1) / ((137 / 100 : ℝ) - 1))
  have h_I_ub : I_exact ≤ 2 := by
    have h1 : Real.log ((4 : ℝ) / (137 / 100 : ℝ)) ≤ Real.log 3 :=
      Real.log_le_log (by norm_num) (by norm_num)
    have h2 : 0 ≤ Real.log (((4 : ℝ) - 1) / ((137 / 100 : ℝ) - 1)) :=
      Real.log_nonneg (by norm_num)
    have h3 : Real.log 3 < 11 / 10 := by linarith only [Real.log_three_lt_d9]
    dsimp [I_exact]
    nlinarith only [h1, h2, h3]
  have hM_lo := riM_and_riDeltaL_bounds.1
  have h_Vz_pos : 0 < mertensProd z := mertensProd_pos_buchstab_and_ri_sandwich.1 z
  have h_S_ub :
      (riM / 4) * (10006 / 10000 : ℝ) *
            ∑ p ∈ S, p2Integrand (Real.log (p : ℝ) / Real.log D_hi) * (1 / (p : ℝ)) +
          (2 / 10000 : ℝ) * ∑ p ∈ S, (1 / (p : ℝ)) ≤
        (riM / 4) * (I_exact + 26 / 10000) := by
    have h1 : (riM / 4) * (10006 / 10000 : ℝ) *
          ∑ p ∈ S, p2Integrand (Real.log (p : ℝ) / Real.log D_hi) * (1 / (p : ℝ)) ≤
        (riM / 4) * (10006 / 10000 : ℝ) * (I_exact + 8 / 10000) :=
      mul_le_mul_of_nonneg_left h_riem (by positivity)
    have h2 : (10006 / 10000 : ℝ) * (I_exact + 8 / 10000) ≤ I_exact + 21 / 10000 := by
      nlinarith only [h_I_ub]
    have h3 : (2 / 10000 : ℝ) * ∑ p ∈ S, (1 / (p : ℝ)) ≤ 4 / 10000 := by
      linarith only [h_inv2]
    have h4 : (4 / 10000 : ℝ) ≤ (riM / 4) * (5 / 10000 : ℝ) := by
      nlinarith only [hM_lo]
    have h5 : (riM / 4) * (10006 / 10000 : ℝ) * (I_exact + 8 / 10000) =
        (riM / 4) * ((10006 / 10000 : ℝ) * (I_exact + 8 / 10000)) := by ring
    have h6 : (riM / 4) * ((10006 / 10000 : ℝ) * (I_exact + 8 / 10000)) ≤
        (riM / 4) * (I_exact + 21 / 10000) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith only [h1, h5, h6, h3, h4]
  have h_shell_total :
      (1000 / 645 : ℝ) * ∑ k ∈ Finset.range (Nat.log 2 (y_nat + 1) + 1),
          (let P_lo : ℕ := max z (2 ^ k)
           let P_hi : ℕ := min (2 * 2 ^ k) (y_nat + 1)
           let D_P : ℝ := D_hi / (2 * (P_lo : ℝ))
           ∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
             (1 - Real.log (p : ℝ) / Real.log y) *
               (riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z / (p : ℝ))) ≤
        mertensProd z * (riM / 4) * ((1000 / 645 : ℝ) * I_exact + 41 / 10000) := by
    have h1 : (1000 / 645 : ℝ) * (mertensProd z * ((riM / 4) * (I_exact + 26 / 10000))) ≤
        mertensProd z * (riM / 4) * ((1000 / 645 : ℝ) * I_exact + 41 / 10000) := by
      have h_eq : (1000 / 645 : ℝ) * (mertensProd z * ((riM / 4) * (I_exact + 26 / 10000))) =
          mertensProd z * (riM / 4) * ((1000 / 645 : ℝ) * I_exact + (1000 / 645 : ℝ) * (26 / 10000)) := by ring
      have h_coef : (1000 / 645 : ℝ) * (26 / 10000) ≤ 41 / 10000 := by norm_num
      have h_mul := mul_le_mul_of_nonneg_left h_coef (mul_nonneg h_Vz_pos.le (by positivity : 0 ≤ riM / 4))
      linarith only [h_eq, h_mul]
    have h2 : ∑ k ∈ Finset.range (Nat.log 2 (y_nat + 1) + 1),
          (let P_lo : ℕ := max z (2 ^ k)
           let P_hi : ℕ := min (2 * 2 ^ k) (y_nat + 1)
           let D_P : ℝ := D_hi / (2 * (P_lo : ℝ))
           ∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
             (1 - Real.log (p : ℝ) / Real.log y) *
               (riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z / (p : ℝ))) ≤
        mertensProd z * ((riM / 4) * (I_exact + 26 / 10000)) := by
      rw [h_split_S] at h_sum_dyad
      exact h_sum_dyad.trans (mul_le_mul_of_nonneg_left h_S_ub h_Vz_pos.le)
    exact (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans h1
  have h_brack := richert_integral_exact_and_brackets.2.2.1
  have h_diff_coef : (1 / 1000 : ℝ) ≤
      (Real.log 3 - 13 / 1000 - 20 / 10000) - ((1000 / 645 : ℝ) * I_exact + 41 / 10000) := by
    dsimp [I_exact]
    linarith only [h_brack]
  have h_final : (1 / 2000 : ℝ) * mertensProd z ≤
      mertensProd z * (riM / 4) *
        ((Real.log 3 - 13 / 1000 - 20 / 10000) - ((1000 / 645 : ℝ) * I_exact + 41 / 10000)) := by
    have h1 : mertensProd z * (riM / 4) * (1 / 1000 : ℝ) ≤
        mertensProd z * (riM / 4) *
          ((Real.log 3 - 13 / 1000 - 20 / 10000) - ((1000 / 645 : ℝ) * I_exact + 41 / 10000)) :=
      mul_le_mul_of_nonneg_left h_diff_coef (mul_nonneg h_Vz_pos.le (by positivity))
    have h2 : (1 / 2000 : ℝ) * mertensProd z ≤ mertensProd z * (riM / 4) * (1 / 1000 : ℝ) := by
      have : (1 / 2000 : ℝ) ≤ (riM / 4) * (1 / 1000 : ℝ) := by linarith only [hM_lo]
      nlinarith only [this, h_Vz_pos]
    exact h2.trans h1
  linarith only [h_final, h_low, h_shell_total]

private lemma eventually_p2_error_lt_margin {c_M : ℝ} (hc_M : 0 < c_M) :
    ∀ᶠ X : ℕ in Filter.atTop,
      let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
      let D_hi : ℝ := (X : ℝ) ^ (585 / 1000 : ℝ)
      let z : ℕ := ⌊D_hi ^ (1 / 4 : ℝ)⌋₊
      let y_nat : ℕ := ⌊D_hi ^ (100 / 137 : ℝ)⌋₊
      5 * ((H : ℝ) / (Real.log (X : ℝ)) ^ 2) + (2 * (H : ℝ) / (z : ℝ) + (y_nat : ℝ)) <
        (c_M / 2000 : ℝ) * ((H : ℝ) / Real.log (X : ℝ)) := by
  have h1 : ∀ᶠ X : ℕ in Filter.atTop, (1000000 : ℕ) ≤ X := Filter.eventually_ge_atTop _
  have h2 : ∀ᶠ X : ℕ in Filter.atTop,
      (30000 / c_M + 10 : ℝ) ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have h3 : ∀ᶠ X : ℕ in Filter.atTop,
      (1 : ℝ) ≤ (1 / 2 : ℝ) * ((X : ℝ) ^ (585 / 4000 : ℝ)) := by
    have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 585 / 4000)).comp
      tendsto_natCast_atTop_atTop
    exact (ht.eventually_ge_atTop 2).mono fun X hX ↦ by
      dsimp only [Function.comp_apply] at hX
      linarith only [hX]
  have h4 : ∀ᶠ X : ℕ in Filter.atTop,
      (1 : ℝ) * (X : ℝ) ^ (36 / 100 : ℝ) ≤ (c_M / (3600000 : ℝ)) * (X : ℝ) ^ (49 / 100 : ℝ) := by
    have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 13 / 100)).comp
      tendsto_natCast_atTop_atTop
    filter_upwards [h1, ht.eventually_ge_atTop (3600000 / c_M)] with X hX1 hX_r
    dsimp only [Function.comp_apply] at hX_r
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    calc (1 : ℝ) * (X : ℝ) ^ (36 / 100 : ℝ)
        ≤ ((c_M / 3600000 : ℝ) * (X : ℝ) ^ (13 / 100 : ℝ)) * (X : ℝ) ^ (36 / 100 : ℝ) := by
          have h_le : 1 ≤ (c_M / 3600000 : ℝ) * (X : ℝ) ^ (13 / 100 : ℝ) := by
            rw [← div_le_iff₀' (by positivity : 0 < c_M / 3600000),
              show (1 : ℝ) / (c_M / 3600000) = 3600000 / c_M by ring]
            exact hX_r
          exact mul_le_mul_of_nonneg_right h_le (by positivity)
      _ = (c_M / 3600000 : ℝ) * ((X : ℝ) ^ (13 / 100 : ℝ) * (X : ℝ) ^ (36 / 100 : ℝ)) := by ring
      _ = (c_M / 3600000 : ℝ) * (X : ℝ) ^ (49 / 100 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; congr 2; norm_num
  have h5 : ∀ᶠ X : ℕ in Filter.atTop,
      (1 : ℝ) * (X : ℝ) ^ (43 / 100 : ℝ) ≤ (c_M / (300000 : ℝ)) * (X : ℝ) ^ (49 / 100 : ℝ) := by
    have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 6 / 100)).comp
      tendsto_natCast_atTop_atTop
    filter_upwards [h1, ht.eventually_ge_atTop (300000 / c_M)] with X hX1 hX_r
    dsimp only [Function.comp_apply] at hX_r
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    calc (1 : ℝ) * (X : ℝ) ^ (43 / 100 : ℝ)
        ≤ ((c_M / 300000 : ℝ) * (X : ℝ) ^ (6 / 100 : ℝ)) * (X : ℝ) ^ (43 / 100 : ℝ) := by
          have h_le : 1 ≤ (c_M / 300000 : ℝ) * (X : ℝ) ^ (6 / 100 : ℝ) := by
            rw [← div_le_iff₀' (by positivity : 0 < c_M / 300000),
              show (1 : ℝ) / (c_M / 300000) = 300000 / c_M by ring]
            exact hX_r
          exact mul_le_mul_of_nonneg_right h_le (by positivity)
      _ = (c_M / 300000 : ℝ) * ((X : ℝ) ^ (6 / 100 : ℝ) * (X : ℝ) ^ (43 / 100 : ℝ)) := by ring
      _ = (c_M / 300000 : ℝ) * (X : ℝ) ^ (49 / 100 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; congr 2; norm_num
  filter_upwards [h1, h2, h3, h4, h5] with X hX1 hlogX hX3 hX4 hX5
  intro H D_hi z y_nat
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have : 0 < 30000 / c_M + 10 := by positivity
    linarith only [hlogX, this]
  have h_log_rpow : Real.log (X : ℝ) ≤ 100 * (X : ℝ) ^ (1 / 100 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 100 : ℝ))
    rw [Real.log_rpow hX_pos] at h
    linarith only [h]
  have hH_lb : 2 * (X : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) := by
    have h_sqrt : (X : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (X : ℝ) := (Real.sqrt_eq_rpow (X : ℝ)).symm
    have hfl : 2 * Real.sqrt (X : ℝ) < (⌊2 * Real.sqrt (X : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hH_eq : (H : ℝ) = (⌊2 * Real.sqrt (X : ℝ)⌋₊ : ℝ) + 1 := by dsimp [H]; push_cast; ring
    linarith only [h_sqrt, hfl, hH_eq]
  have hH_ub : (H : ℝ) ≤ 3 * (X : ℝ) ^ (1 / 2 : ℝ) := by
    have h_sqrt : (X : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (X : ℝ) := (Real.sqrt_eq_rpow (X : ℝ)).symm
    have h_sq1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 1 ≤ X)
    have hfl : (⌊2 * Real.sqrt (X : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := Nat.floor_le (by positivity)
    have hH_eq : (H : ℝ) = (⌊2 * Real.sqrt (X : ℝ)⌋₊ : ℝ) + 1 := by dsimp [H]; push_cast; ring
    linarith only [h_sqrt, h_sq1, hfl, hH_eq]
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have h_main_rpow : (c_M / 100000 : ℝ) * (X : ℝ) ^ (49 / 100 : ℝ) ≤
      (c_M / 2000 : ℝ) * ((H : ℝ) / Real.log (X : ℝ)) := by
    have h1' : 2 * (X : ℝ) ^ (1 / 2 : ℝ) / (100 * (X : ℝ) ^ (1 / 100 : ℝ)) ≤
        (H : ℝ) / Real.log (X : ℝ) :=
      div_le_div₀ (by positivity) hH_lb (by positivity) h_log_rpow
    have h2' : 2 * (X : ℝ) ^ (1 / 2 : ℝ) / (100 * (X : ℝ) ^ (1 / 100 : ℝ)) =
        (1 / 50 : ℝ) * (X : ℝ) ^ (49 / 100 : ℝ) := by
      have h_split : (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) ^ (49 / 100 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) := by
        rw [← Real.rpow_add hX_pos]; congr 1; norm_num
      rw [h_split]
      field_simp [(Real.rpow_pos_of_pos hX_pos (1 / 100 : ℝ)).ne']
      ring
    have h3' := mul_le_mul_of_nonneg_left (h2' ▸ h1') (by positivity : 0 ≤ c_M / 2000)
    linarith only [h3']
  have h_t1 : 5 * ((H : ℝ) / (Real.log (X : ℝ)) ^ 2) <
      (1 / 3 : ℝ) * ((c_M / 2000 : ℝ) * ((H : ℝ) / Real.log (X : ℝ))) := by
    have h_cmp : 5 / Real.log (X : ℝ) < c_M / 6000 := by
      rw [div_lt_div_iff₀ hlogX_pos (by norm_num)]
      have h_prod : 30000 < c_M * Real.log (X : ℝ) := by
        have h1' : 30000 + 10 * c_M ≤ c_M * Real.log (X : ℝ) := by
          have h := mul_le_mul_of_nonneg_left hlogX hc_M.le
          have h_eq : c_M * (30000 / c_M + 10) = 30000 + 10 * c_M := by
            field_simp [hc_M.ne']
          linarith only [h, h_eq]
        linarith only [h1', hc_M]
      linarith only [h_prod]
    have h_mul := mul_lt_mul_of_pos_right h_cmp (div_pos hH_pos hlogX_pos)
    linarith only [h_mul,
      show 5 / Real.log (X : ℝ) * ((H : ℝ) / Real.log (X : ℝ)) =
        5 * ((H : ℝ) / (Real.log (X : ℝ)) ^ 2) by ring,
      show c_M / 6000 * ((H : ℝ) / Real.log (X : ℝ)) =
        (1 / 3 : ℝ) * ((c_M / 2000 : ℝ) * ((H : ℝ) / Real.log (X : ℝ))) by ring]
  have h_z_lb : (1 / 2 : ℝ) * (X : ℝ) ^ (585 / 4000 : ℝ) ≤ (z : ℝ) := by
    have h_eq : D_hi ^ (1 / 4 : ℝ) = (X : ℝ) ^ (585 / 4000 : ℝ) := by
      dsimp [D_hi]; rw [← Real.rpow_mul hX_pos.le]; norm_num
    have hfl : D_hi ^ (1 / 4 : ℝ) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h_eq, hfl, hX3]
  have h_z_pos : (0 : ℝ) < (z : ℝ) := by linarith only [hX3, h_z_lb]
  have h_t2 : 2 * (H : ℝ) / (z : ℝ) ≤
      (1 / 3 : ℝ) * ((c_M / 2000 : ℝ) * ((H : ℝ) / Real.log (X : ℝ))) := by
    have h_div : 2 * (H : ℝ) / (z : ℝ) ≤ 12 * (X : ℝ) ^ (36 / 100 : ℝ) := by
      have h1' : 2 * (H : ℝ) / (z : ℝ) ≤
          2 * (3 * (X : ℝ) ^ (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (X : ℝ) ^ (585 / 4000 : ℝ)) :=
        div_le_div₀ (by positivity) (by linarith only [hH_ub]) (by positivity) h_z_lb
      have h2' : 2 * (3 * (X : ℝ) ^ (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (X : ℝ) ^ (585 / 4000 : ℝ)) =
          12 * (X : ℝ) ^ (1 / 2 - 585 / 4000 : ℝ) := by
        rw [Real.rpow_sub hX_pos]; ring
      have h3' : (X : ℝ) ^ (1 / 2 - 585 / 4000 : ℝ) ≤ (X : ℝ) ^ (36 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      linarith only [h1', h2', h3']
    have h4' : 12 * (X : ℝ) ^ (36 / 100 : ℝ) ≤ (1 / 3 : ℝ) * ((c_M / 100000 : ℝ) * (X : ℝ) ^ (49 / 100 : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hX4 (by norm_num : (0 : ℝ) ≤ 12)
      linarith only [h]
    linarith only [h_div, h4', h_main_rpow]
  have h_t3 : (y_nat : ℝ) ≤ (1 / 3 : ℝ) * ((c_M / 2000 : ℝ) * ((H : ℝ) / Real.log (X : ℝ))) := by
    have h_ub : (y_nat : ℝ) ≤ (X : ℝ) ^ (43 / 100 : ℝ) := by
      have h_fl : (y_nat : ℝ) ≤ D_hi ^ (100 / 137 : ℝ) := Nat.floor_le (by positivity)
      have h_eq : D_hi ^ (100 / 137 : ℝ) = (X : ℝ) ^ (585 / 1370 : ℝ) := by
        dsimp [D_hi]; rw [← Real.rpow_mul hX_pos.le]; norm_num
      have h_rp : (X : ℝ) ^ (585 / 1370 : ℝ) ≤ (X : ℝ) ^ (43 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      linarith only [h_fl, h_eq, h_rp]
    have h4' : (X : ℝ) ^ (43 / 100 : ℝ) ≤ (1 / 3 : ℝ) * ((c_M / 100000 : ℝ) * (X : ℝ) ^ (49 / 100 : ℝ)) := by
      linarith only [hX5]
    linarith only [h_ub, h4', h_main_rpow]
  linarith only [h_t1, h_t2, h_t3]

/-! ### Section 4: Unconditional `P₂` in Every Large Square-Root & Andrica Window -/

/-- The eligible positive Richert support at the parameters used for square-root windows.
The sieve level is `X^(585/1000)`, with roughness cutoff `⌊X^(117/800)⌋₊`. -/
noncomputable def richertP2WindowSupport (X : ℕ) (A : Finset ℕ) : Finset ℕ :=
  let D : ℝ := (X : ℝ) ^ (585 / 1000 : ℝ)
  richertSupport A 2 ⌊D ^ (1 / 4 : ℝ)⌋₊ (645 / 1000) (D ^ (100 / 137 : ℝ))

/-- Membership spells out the prime cutoff, square exclusions, weight and factor count. -/
theorem mem_richertP2WindowSupport_iff {X m : ℕ} {A : Finset ℕ} :
    let z := ⌊(X : ℝ) ^ (117 / 800 : ℝ)⌋₊
    let y := (X : ℝ) ^ (117 / 274 : ℝ)
    m ∈ richertP2WindowSupport X A ↔ m ∈ A ∧
      (∀ p ∈ z.primesBelow, ¬ p ∣ m) ∧
      (∀ p ∈ (Nat.floor y + 1).primesBelow \ z.primesBelow, ¬ p ^ 2 ∣ m) ∧
      0 < richertWeight (645 / 1000) y z m ∧ m.primeFactorsList.length ≤ 2 := by
  classical
  simp only [richertP2WindowSupport, richertSupport, Finset.mem_filter,
    ← Real.rpow_mul (Nat.cast_nonneg X),
    show (585 / 1000 : ℝ) * (1 / 4) = 117 / 800 by norm_num,
    show (585 / 1000 : ℝ) * (100 / 137) = 117 / 274 by norm_num]

/-- For each positive coefficient below `exp(-γ)/4000`, the square-root window
eventually contains more than `c H / log X` distinct eligible rough primes or semiprimes. -/
theorem eventually_lt_card_richertP2Support_in_sqrt_interval {c : ℝ}
    (hc : c < Real.exp (-Real.eulerMascheroniConstant) / 4000) :
    ∀ᶠ X : ℕ in Filter.atTop,
      let H := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
      c * ((H : ℝ) / Real.log (X : ℝ)) <
        ((richertP2WindowSupport X (Finset.Ioc X (X + H))).card : ℝ) := by
  obtain ⟨η₀, S₀, Z₀_hi, hη₀_pos, hS₀_20, hZ₀_hi2, h_box_bar⟩ :=
    riBoxRoughMain_asymptotic_barrier_bounds (ε := (1 / 10000 : ℝ)) (by norm_num)
  obtain ⟨Z₀_lo, hZ₀_lo2, h_main_bar⟩ :=
    riMain_asymptotic_barrier_bounds (ε := (1 / 10000 : ℝ)) (by norm_num)
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_sum_prime_inv_sdiff_sub_log_log_le
  let η : ℝ := min η₀ (1 / 10000)
  have hη_pos : 0 < η := lt_min hη₀_pos (by norm_num)
  have hη_le0 : η ≤ η₀ := min_le_left _ _
  have hη_le : η ≤ 1 / 10000 := min_le_right _ _
  have hη_100 : η ≤ 1 / 100 := hη_le.trans (by norm_num)
  let c_z : ℝ := min (1 / 4000 : ℝ) (1 / (4000 * S₀))
  have hS₀_pos : 0 < S₀ := by linarith only [hS₀_20]
  have hcz_pos : 0 < c_z := lt_min (by norm_num) (by positivity)
  have hcz_le : c_z ≤ 1 / 4000 := min_le_left _ _
  have hS₀_cz : S₀ * c_z ≤ 1 / 4000 := by
    calc S₀ * c_z ≤ S₀ * (1 / (4000 * S₀)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hS₀_pos.le
      _ = 1 / 4000 := by field_simp [hS₀_pos.ne']
  let c_M : ℝ := (1 / 2 : ℝ) * Real.exp (-Real.eulerMascheroniConstant)
  have h_mert_ev : ∀ᶠ N : ℕ in Filter.atTop,
      c_M ≤ Real.log (N : ℝ) * mertensProd N := by
    have h_lt : c_M < Real.exp (-Real.eulerMascheroniConstant) := by
      dsimp [c_M]; linarith only [Real.exp_pos (-Real.eulerMascheroniConstant)]
    exact tendsto_log_mul_prod_one_sub_inv_prime (Ici_mem_nhds h_lt)
  obtain ⟨N_m, hNm⟩ := Filter.eventually_atTop.mp h_mert_ev
  let Z_req : ℕ := max Z₀_lo Z₀_hi
  let Z_z_req : ℕ := max 10000 N_m
  let L_req : ℝ := max 100000
    (max (2 * max 300 (10000 * 10000 * (16 + 4 * C)))
      (max (20000 * (137 / 37 : ℝ) * Real.log 2)
        (max ((8 * (1 + η) / η) * Real.log 2)
          (max (Real.log ((Z_req + 2 : ℕ) : ℝ) / c_z)
            (8 * Real.log ((Z_z_req + 2 : ℕ) : ℝ))))))
  have h_ev_disc := eventually_product_sieve_discrepancy_level_point585 hη_pos hη_100 hcz_pos hcz_le
  have h_ev_rich := eventually_richert_prime_twisted_discrepancy_level_point585 hη_pos hη_100 hcz_pos hcz_le
  have h_reserve : 0 < c_M - 2000 * c := by dsimp [c_M]; linarith only [hc]
  have h_ev_err := eventually_p2_error_lt_margin h_reserve
  have h_ev_X : ∀ᶠ X : ℕ in Filter.atTop, 1000000 ≤ X := Filter.eventually_ge_atTop _
  have h_ev_L : ∀ᶠ X : ℕ in Filter.atTop, L_req ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop L_req
  filter_upwards [h_ev_disc, h_ev_rich, h_ev_err, h_ev_X, h_ev_L] with X h_disc h_rich h_err hX1M hlogX_L
  let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
  let A : Finset ℕ := Finset.Ioc X (X + H)
  let D_lo : ℝ := (X : ℝ) ^ (5 / 10000 : ℝ)
  let D_hi : ℝ := (X : ℝ) ^ (585 / 1000 : ℝ)
  let z₀ : ℕ := ⌊(X : ℝ) ^ c_z⌋₊
  let z : ℕ := ⌊D_hi ^ (1 / 4 : ℝ)⌋₊
  let y : ℝ := D_hi ^ (100 / 137 : ℝ)
  let y_nat : ℕ := ⌊y⌋₊
  let E : ℕ → ℝ := expBoxUpper z₀ z η
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_100k : 100000 ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hlogX_L
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_100k]
  have hlogDhi_eq : Real.log D_hi = (585 / 1000 : ℝ) * Real.log (X : ℝ) := by
    dsimp [D_hi]; exact Real.log_rpow hX_pos _
  have hlogDlo_eq : Real.log D_lo = (5 / 10000 : ℝ) * Real.log (X : ℝ) := by
    dsimp [D_lo]; exact Real.log_rpow hX_pos _
  have hD_hi_gt1 : 1 < D_hi := Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < X)) (by norm_num)
  have hD_hi_pos : 0 < D_hi := by linarith only [hD_hi_gt1]
  have hD_lo_ge1 : 1 ≤ D_lo := Real.one_le_rpow hX_ge1 (by norm_num)
  have hD_hi_log : max 300 (10000 * 10000 * (16 + 4 * C)) ≤ Real.log D_hi := by
    have h1 : 2 * max 300 (10000 * 10000 * (16 + 4 * C)) ≤ Real.log (X : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlogX_L
    have hmax_pos : 0 ≤ max (300 : ℝ) (10000 * 10000 * (16 + 4 * C)) :=
      le_trans (by norm_num) (le_max_left _ _)
    calc max (300 : ℝ) (10000 * 10000 * (16 + 4 * C))
        ≤ (585 / 1000 : ℝ) * (2 * max (300 : ℝ) (10000 * 10000 * (16 + 4 * C))) := by
          rw [← mul_assoc]; exact le_mul_of_one_le_left hmax_pos (by norm_num)
      _ ≤ (585 / 1000 : ℝ) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = Real.log D_hi := hlogDhi_eq.symm
  have h_log2_D : 10000 * (137 / 37 : ℝ) * Real.log 2 ≤ Real.log D_hi := by
    have h1 : 20000 * (137 / 37 : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlogX_L
    have h_nn : 0 ≤ (137 / 37 : ℝ) * Real.log 2 := by positivity
    calc 10000 * (137 / 37 : ℝ) * Real.log 2
        ≤ (585 / 1000 : ℝ) * (20000 * (137 / 37 : ℝ) * Real.log 2) := by nlinarith only [h_nn]
      _ ≤ (585 / 1000 : ℝ) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = Real.log D_hi := hlogDhi_eq.symm
  have h_log2_η : Real.log 2 ≤ (η / (4 * (1 + η))) * Real.log D_hi := by
    have h1 : (8 * (1 + η) / η) * Real.log 2 ≤ Real.log (X : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))).trans hlogX_L
    have h_eq : (η / (4 * (1 + η))) * ((8 * (1 + η) / η) * Real.log 2) = 2 * Real.log 2 := by
      have h1η : 1 + η ≠ 0 := by linarith only [hη_pos]
      field_simp [hη_pos.ne', h1η]; ring
    have h_l2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    have h_mul : 2 * Real.log 2 ≤ (η / (4 * (1 + η))) * Real.log (X : ℝ) := by
      rw [← h_eq]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h_mul2 : (585 / 1000 : ℝ) * (2 * Real.log 2) ≤
        (585 / 1000 : ℝ) * ((η / (4 * (1 + η))) * Real.log (X : ℝ)) :=
      mul_le_mul_of_nonneg_left h_mul (by norm_num)
    have h_eq2 : (585 / 1000 : ℝ) * ((η / (4 * (1 + η))) * Real.log (X : ℝ)) =
        (η / (4 * (1 + η))) * Real.log D_hi := by
      rw [hlogDhi_eq]; ring
    linarith only [h_mul2, h_eq2, h_l2_nn]
  have hz₀_ge_req : Z_req ≤ z₀ := by
    have h1 : Real.log ((Z_req + 2 : ℕ) : ℝ) / c_z ≤ Real.log (X : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hlogX_L
    have h_l : Real.log ((Z_req + 2 : ℕ) : ℝ) ≤ Real.log ((X : ℝ) ^ c_z) := by
      rw [Real.log_rpow hX_pos, mul_comm]
      exact (div_le_iff₀ hcz_pos).mp h1
    have h_pow : ((Z_req + 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ c_z :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp h_l
    have h_fl : Z_req + 2 ≤ z₀ := Nat.le_floor h_pow
    omega
  have hz₀_ge_lo : Z₀_lo ≤ z₀ := (le_max_left _ _).trans hz₀_ge_req
  have hz₀_ge_hi : Z₀_hi ≤ z₀ := (le_max_right _ _).trans hz₀_ge_req
  have hz₀_2 : 2 ≤ z₀ := by omega
  have hz₀_gt1 : (1 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 1 < z₀)
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos hz₀_gt1
  have hz_ge_req : Z_z_req ≤ z := by
    have h1 : 8 * Real.log ((Z_z_req + 2 : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hlogX_L
    have h_l : Real.log ((Z_z_req + 2 : ℕ) : ℝ) ≤ Real.log (D_hi ^ (1 / 4 : ℝ)) := by
      rw [Real.log_rpow hD_hi_pos, hlogDhi_eq]
      have h_nn : 0 ≤ Real.log (X : ℝ) := hlogX_pos.le
      linarith only [h1, h_nn]
    have h_pow : ((Z_z_req + 2 : ℕ) : ℝ) ≤ D_hi ^ (1 / 4 : ℝ) :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp h_l
    have h_fl : Z_z_req + 2 ≤ z := Nat.le_floor h_pow
    omega
  have hz_10000_nat : 10000 ≤ z := (le_max_left _ _).trans hz_ge_req
  have hz_Nm : N_m ≤ z := (le_max_right _ _).trans hz_ge_req
  have hz_10000 : (10000 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_10000_nat
  have hz_2 : 2 ≤ z := by omega
  have hz_gt1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 1 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos hz_gt1
  have hz₀z : z₀ ≤ z := by
    apply Nat.floor_mono
    have h_eq : D_hi ^ (1 / 4 : ℝ) = (X : ℝ) ^ (585 / 4000 : ℝ) := by
      dsimp [D_hi]; rw [← Real.rpow_mul hX_pos.le]; norm_num
    rw [h_eq]
    exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hcz_le])
  have hz_ynat : z ≤ y_nat := by
    apply Nat.floor_mono
    exact Real.rpow_le_rpow_of_exponent_le hD_hi_gt1.le (by norm_num)
  have hz₀_ub : (z₀ : ℝ) ≤ (X : ℝ) ^ c_z := Nat.floor_le (by positivity)
  have hz₀_sq_Dlo : (z₀ : ℝ) ^ 2 ≤ D_lo := by
    calc (z₀ : ℝ) ^ 2 ≤ ((X : ℝ) ^ c_z) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hz₀_ub 2
      _ = (X : ℝ) ^ (2 * c_z) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; push_cast; ring
      _ ≤ D_lo := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hcz_le])
  have hz₀D_lo : (z₀ : ℝ) ≤ D_lo := by
    have hz₀1 : (1 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ z₀)
    exact (by nlinarith only [hz₀1] : (z₀ : ℝ) ≤ (z₀ : ℝ) ^ 2).trans hz₀_sq_Dlo
  have h_logz₀_ub : Real.log (z₀ : ℝ) ≤ c_z * Real.log (X : ℝ) := by
    calc Real.log (z₀ : ℝ) ≤ Real.log ((X : ℝ) ^ c_z) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < z₀)) hz₀_ub
      _ = c_z * Real.log (X : ℝ) := Real.log_rpow hX_pos _
  have hs_lo : 40 ≤ Real.log D_lo / Real.log (z₀ : ℝ) := by
    rw [le_div_iff₀ hlogz₀_pos, hlogDlo_eq]
    have h20 : 20 * c_z ≤ S₀ * c_z := mul_le_mul_of_nonneg_right hS₀_20 hcz_pos.le
    have h1 : 40 * c_z ≤ 5 / 10000 := by linarith only [h20, hS₀_cz]
    have h2 : 40 * Real.log (z₀ : ℝ) ≤ 40 * (c_z * Real.log (X : ℝ)) :=
      mul_le_mul_of_nonneg_left h_logz₀_ub (by norm_num)
    have h3 : (40 * c_z) * Real.log (X : ℝ) ≤ (5 / 10000 : ℝ) * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_right h1 hlogX_pos.le
    linarith only [h2, h3]
  have hz_ub : (z : ℝ) ≤ D_hi ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have h_z_lb : (1 / 2 : ℝ) * D_hi ^ (1 / 4 : ℝ) ≤ (z : ℝ) := by
    have hfl : D_hi ^ (1 / 4 : ℝ) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
    have hz_ge1 : (1 : ℝ) ≤ (z : ℝ) := by linarith only [hz_10000]
    linarith only [hfl, hz_ge1]
  have h_logz_ub : Real.log (z : ℝ) ≤ (1 / 4 : ℝ) * Real.log D_hi := by
    calc Real.log (z : ℝ) ≤ Real.log (D_hi ^ (1 / 4 : ℝ)) :=
          Real.log_le_log (by linarith only [hz_10000]) hz_ub
      _ = (1 / 4 : ℝ) * Real.log D_hi := Real.log_rpow hD_hi_pos _
  have hσ₀ : 40000 / 10001 ≤ Real.log D_hi / ((1 + η) * Real.log (z : ℝ)) := by
    rw [le_div_iff₀ (mul_pos (by linarith only [hη_pos]) hlogz_pos)]
    have h1 : (1 + η) * Real.log (z : ℝ) ≤ (10001 / 10000 : ℝ) * ((1 / 4 : ℝ) * Real.log D_hi) :=
      mul_le_mul (by linarith only [hη_le]) h_logz_ub hlogz_pos.le (by norm_num)
    nlinarith only [h1]
  have h_expBox := expBox_properties hz₀_2 hz₀z hη_pos
  have hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p := h_expBox.2.2.2.2.1
  have hE_le : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ (p : ℝ) ^ (1 + η) := by
    intro p hp
    have hp_s := Finset.mem_sdiff.mp hp
    have hp_lt : p < z := (Nat.mem_primesBelow.mp hp_s.1).1
    have hp_pr := (Nat.mem_primesBelow.mp hp_s.1).2
    have hp_ge : z₀ ≤ p := by
      by_contra hlt; exact hp_s.2 (Nat.mem_primesBelow.mpr ⟨lt_of_not_ge hlt, hp_pr⟩)
    exact h_expBox.2.2.2.2.2.2 p hp_ge hp_lt
  have h_Dhi_rpow_big : (2 : ℝ) ≤ D_hi ^ (1 / 100 : ℝ) := by
    have hl2 : Real.log (2 : ℝ) ≤ Real.log (D_hi ^ (1 / 100 : ℝ)) := by
      rw [Real.log_rpow hD_hi_pos]
      have h1 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
      have h300 : 300 ≤ Real.log D_hi := (le_max_left _ _).trans hD_hi_log
      linarith only [h1, h300]
    exact (Real.log_le_log_iff (by norm_num) (by positivity)).mp hl2
  have h_X_rpow_20 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 20 : ℝ) := by
    have hl2 : Real.log (2 : ℝ) ≤ Real.log ((X : ℝ) ^ (1 / 20 : ℝ)) := by
      rw [Real.log_rpow hX_pos]
      have h1 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
      linarith only [h1, hlogX_100k]
    exact (Real.log_le_log_iff (by norm_num) (by positivity)).mp hl2
  have hDP_bounds : ∀ P_lo : ℕ, 1 ≤ P_lo → P_lo ≤ y_nat →
      1 ≤ D_hi / (2 * (P_lo : ℝ)) ∧
      (∀ q ∈ z.primesBelow \ z₀.primesBelow, E q ≤ D_hi / (2 * (P_lo : ℝ))) ∧
      S₀ * Real.log (z₀ : ℝ) ≤ Real.log (D_hi / (2 * (P_lo : ℝ))) ∧
      (1 / 2 : ℝ) * D_hi ^ (37 / 137 : ℝ) ≤ D_hi / (2 * (P_lo : ℝ)) := by
    intro P_lo hP_pos1 hP_lo
    have hP_pos : (0 : ℝ) < (P_lo : ℝ) := by exact_mod_cast hP_pos1
    have h_P_y : (P_lo : ℝ) ≤ D_hi ^ (100 / 137 : ℝ) :=
      (by exact_mod_cast hP_lo : (P_lo : ℝ) ≤ (y_nat : ℝ)).trans (Nat.floor_le (by positivity))
    have h_DP_lb : (1 / 2 : ℝ) * D_hi ^ (37 / 137 : ℝ) ≤ D_hi / (2 * (P_lo : ℝ)) := by
      have h_eq : (1 / 2 : ℝ) * D_hi ^ (37 / 137 : ℝ) = D_hi / (2 * D_hi ^ (100 / 137 : ℝ)) := by
        rw [eq_div_iff (by positivity)]
        calc ((1 / 2 : ℝ) * D_hi ^ (37 / 137 : ℝ)) * (2 * D_hi ^ (100 / 137 : ℝ))
            = D_hi ^ (37 / 137 : ℝ) * D_hi ^ (100 / 137 : ℝ) := by ring
          _ = D_hi := by rw [← Real.rpow_add hD_hi_pos]; norm_num
      rw [h_eq]
      exact div_le_div_of_nonneg_left hD_hi_pos.le (by positivity)
        (mul_le_mul_of_nonneg_left h_P_y (by norm_num))
    have h_Dhi_ge_X : (X : ℝ) ^ (1 / 10 : ℝ) ≤ (1 / 2 : ℝ) * D_hi ^ (37 / 137 : ℝ) := by
      have h_eq : D_hi ^ (37 / 137 : ℝ) = (X : ℝ) ^ (585 / 1000 * (37 / 137) : ℝ) := by
        dsimp [D_hi]; rw [← Real.rpow_mul hX_pos.le]
      rw [h_eq]
      calc (X : ℝ) ^ (1 / 10 : ℝ)
          ≤ ((1 / 2 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ)) * (X : ℝ) ^ (1 / 10 : ℝ) :=
            le_mul_of_one_le_left (by positivity) (by linarith only [h_X_rpow_20])
        _ = (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 20 + 1 / 10 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hX_pos]
        _ ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (585 / 1000 * (37 / 137) : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)) (by norm_num)
    have h_DP_ge1 : 1 ≤ D_hi / (2 * (P_lo : ℝ)) :=
      (Real.one_le_rpow hX_ge1 (by norm_num)).trans (h_Dhi_ge_X.trans h_DP_lb)
    have hE_DP : ∀ q ∈ z.primesBelow \ z₀.primesBelow, E q ≤ D_hi / (2 * (P_lo : ℝ)) := by
      intro q hq
      have hq_lt : q < z := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hq).1).1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by
        exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hq).1).2.pos
      have h_Eq_z : E q ≤ (z : ℝ) ^ (1 + η) :=
        (hE_le q hq).trans (Real.rpow_le_rpow hq_pos.le (by exact_mod_cast hq_lt.le) (by linarith only [hη_pos]))
      have h_z_Dhi : (z : ℝ) ^ (1 + η) ≤ D_hi ^ ((1 + η) / 4) := by
        have h1 : (z : ℝ) ^ (1 + η) ≤ (D_hi ^ (1 / 4 : ℝ)) ^ (1 + η) :=
          Real.rpow_le_rpow (by linarith only [hz_10000]) hz_ub (by linarith only [hη_pos])
        rw [← Real.rpow_mul hD_hi_pos.le] at h1
        simpa only [one_div, inv_mul_eq_div] using h1
      have h_exp_cmp : 1 / 100 + (1 + η) / 4 ≤ 37 / 137 := by linarith only [hη_le]
      have h_Dhi_cmp : D_hi ^ ((1 + η) / 4) ≤ (1 / 2 : ℝ) * D_hi ^ (37 / 137 : ℝ) := by
        calc D_hi ^ ((1 + η) / 4)
            = (1 : ℝ) * D_hi ^ ((1 + η) / 4) := (one_mul _).symm
          _ ≤ ((1 / 2 : ℝ) * D_hi ^ (1 / 100 : ℝ)) * D_hi ^ ((1 + η) / 4) :=
              mul_le_mul_of_nonneg_right (by linarith only [h_Dhi_rpow_big]) (by positivity)
          _ = (1 / 2 : ℝ) * (D_hi ^ (1 / 100 : ℝ) * D_hi ^ ((1 + η) / 4)) := by ring
          _ = (1 / 2 : ℝ) * D_hi ^ (1 / 100 + (1 + η) / 4 : ℝ) := by rw [← Real.rpow_add hD_hi_pos]
          _ ≤ (1 / 2 : ℝ) * D_hi ^ (37 / 137 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD_hi_gt1.le h_exp_cmp) (by norm_num)
      exact h_Eq_z.trans (h_z_Dhi.trans (h_Dhi_cmp.trans h_DP_lb))
    have h_log_S0 : S₀ * Real.log (z₀ : ℝ) ≤ Real.log (D_hi / (2 * (P_lo : ℝ))) := by
      have h1 : S₀ * Real.log (z₀ : ℝ) ≤ (1 / 4000 : ℝ) * Real.log (X : ℝ) := by
        have h := mul_le_mul_of_nonneg_left h_logz₀_ub hS₀_pos.le
        have h2 : (S₀ * c_z) * Real.log (X : ℝ) ≤ (1 / 4000 : ℝ) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right hS₀_cz hlogX_pos.le
        linarith only [h, h2]
      have h2 : (1 / 10 : ℝ) * Real.log (X : ℝ) ≤ Real.log (D_hi / (2 * (P_lo : ℝ))) := by
        rw [← Real.log_rpow hX_pos]
        exact Real.log_le_log (by positivity) (h_Dhi_ge_X.trans h_DP_lb)
      linarith only [h1, h2, hlogX_pos]
    exact ⟨h_DP_ge1, hE_DP, h_log_S0, h_DP_lb⟩
  have hDP_z := hDP_bounds z (by omega) hz_ynat
  have hE_Dhi : ∀ q ∈ z.primesBelow \ z₀.primesBelow, E q ≤ D_hi := by
    intro q hq
    have h1 := hDP_z.2.1 q hq
    have h_2z : (1 : ℝ) ≤ 2 * (z : ℝ) := by linarith only [hz_10000]
    exact h1.trans (div_le_self hD_hi_pos.le h_2z)
  have hS₀_Dhi : S₀ * Real.log (z₀ : ℝ) ≤ Real.log D_hi := by
    have h1 := hDP_z.2.2.1
    have h2 : D_hi / (2 * (z : ℝ)) ≤ D_hi := div_le_self hD_hi_pos.le (by linarith only [hz_10000])
    have h3 : Real.log (D_hi / (2 * (z : ℝ))) ≤ Real.log D_hi :=
      Real.log_le_log (by positivity) h2
    exact h1.trans h3
  have h_lo_bar := h_main_bar z₀ hz₀_ge_lo D_lo
  have h_hi_bar := h_box_bar η hη_pos hη_le0 z₀ z D_hi E hz₀_ge_hi hz₀z hD_hi_gt1.le
    hE_ge hE_le hE_Dhi hS₀_Dhi
  have h_hi_U_shells : ∀ k ∈ Finset.range (Nat.log 2 (y_nat + 1) + 1),
      let P_lo : ℕ := max z (2 ^ k)
      let P_hi : ℕ := min (2 * 2 ^ k) (y_nat + 1)
      let D_P : ℝ := D_hi / (2 * (P_lo : ℝ))
      (P_hi.primesBelow \ P_lo.primesBelow).Nonempty →
        riBoxRoughMainUpper D_P E z₀ z ≤
          (∏ q ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / (q : ℝ))) *
            (riPhiUpper (Real.log D_P / ((1 + η) * Real.log (z : ℝ))) + 1 / 10000) := by
    intro k _ P_lo P_hi D_P hne
    obtain ⟨p₀, hp₀⟩ := hne
    have hp₀_s := Finset.mem_sdiff.mp hp₀
    have hp₀_lt : p₀ < P_hi := (Nat.mem_primesBelow.mp hp₀_s.1).1
    have hp₀_pr := (Nat.mem_primesBelow.mp hp₀_s.1).2
    have hp₀_ge : P_lo ≤ p₀ := by
      by_contra hlt; exact hp₀_s.2 (Nat.mem_primesBelow.mpr ⟨lt_of_not_ge hlt, hp₀_pr⟩)
    have hP_pos : 1 ≤ P_lo := le_trans (by omega : 1 ≤ z) (le_max_left _ _)
    have hP_le_y : P_lo ≤ y_nat :=
      Nat.lt_succ_iff.mp (lt_of_le_of_lt hp₀_ge (lt_of_lt_of_le hp₀_lt (min_le_right _ _)))
    obtain ⟨hDP1, hE_DP, hS₀_DP, hDP_lb⟩ := hDP_bounds P_lo hP_pos hP_le_y
    have hσP_ge1 : 1 ≤ Real.log D_P / ((1 + η) * Real.log (z : ℝ)) := by
      rw [le_div_iff₀ (mul_pos (by linarith only [hη_pos]) hlogz_pos), one_mul]
      have h_num : (37 / 137 - 1 / 10000 : ℝ) * Real.log D_hi ≤ Real.log D_P := by
        have h1 : Real.log ((1 / 2 : ℝ) * D_hi ^ (37 / 137 : ℝ)) ≤ Real.log D_P :=
          Real.log_le_log (by positivity) hDP_lb
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_div one_ne_zero (by norm_num),
          Real.log_one, zero_sub, Real.log_rpow hD_hi_pos] at h1
        have h_l2 : Real.log 2 ≤ (1 / 10000 : ℝ) * Real.log D_hi := by
          have : (10000 : ℝ) * Real.log 2 ≤ Real.log D_hi := by
            have h_pos2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
            nlinarith only [h_log2_D, h_pos2]
          linarith only [this]
        linarith only [h1, h_l2]
      have h_den : (1 + η) * Real.log (z : ℝ) ≤ (10001 / 40000 : ℝ) * Real.log D_hi := by
        have h1η_ub : 1 + η ≤ 1 + 1 / 10000 := by linarith only [hη_le]
        have h := mul_le_mul h1η_ub h_logz_ub hlogz_pos.le (by norm_num)
        have h_eq : (1 + 1 / 10000 : ℝ) * ((1 / 4 : ℝ) * Real.log D_hi) =
            (10001 / 40000 : ℝ) * Real.log D_hi := by ring
        linarith only [h, h_eq]
      have hDhi_log_pos : 0 < Real.log D_hi := Real.log_pos hD_hi_gt1
      linarith only [h_num, h_den, hDhi_log_pos]
    exact (h_box_bar η hη_pos hη_le0 z₀ z D_P E hz₀_ge_hi hz₀z hDP1 hE_ge hE_le hE_DP hS₀_DP).1 hσP_ge1
  have h_net := p2_net_main_term_lower hC_pos hC hη_pos hη_le hz₀_2 hz₀z hD_lo_ge1 hz₀_sq_Dlo
    hD_hi_gt1 hD_hi_log rfl hz_10000 h_z_lb h_log2_D h_log2_η hE_ge hE_Dhi hs_lo hσ₀
    (h_lo_bar.2 hz₀_sq_Dlo) (h_lo_bar.1 hz₀D_lo) (h_hi_bar.2 (by linarith only [hσ₀]))
    (h_hi_bar.1 (by linarith only [hσ₀])) h_hi_U_shells
  have hA_pos : ∀ m ∈ A, 0 < m := fun m hm ↦ by
    have hm_i := Finset.mem_Ioc.mp hm; omega
  have hA_ge1 : ∀ m ∈ A, 1 ≤ m := fun m hm ↦ hA_pos m hm
  have h_split_A := product_sieve_split_bounds A hA_pos hD_lo_ge1 hz₀D_lo hD_hi_gt1.le hE_ge hz₀_2 hz₀z hE_Dhi
  have h_fact_A := product_sieve_main_term_factorization (H : ℝ) D_lo D_hi E z₀ z
  have h_disc_sum :
      |(∑ d_lo ∈ riLowerSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_hi E z₀ z,
          (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
            ((((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ) -
              (H : ℝ) / ((d_lo * d_hi : ℕ) : ℝ)))) +
        (∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughLowerSet D_hi E z₀ z,
          (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
            ((((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ) -
              (H : ℝ) / ((d_lo * d_hi : ℕ) : ℝ)))) -
        (∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_hi E z₀ z,
          (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
            ((((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ) -
              (H : ℝ) / ((d_lo * d_hi : ℕ) : ℝ))))| ≤
        3 * ((H : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    let S1 : ℝ := ∑ d_lo ∈ riLowerSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_hi E z₀ z,
      (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
        ((((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ) -
          (H : ℝ) / ((d_lo * d_hi : ℕ) : ℝ)))
    let S2 : ℝ := ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughLowerSet D_hi E z₀ z,
      (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
        ((((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ) -
          (H : ℝ) / ((d_lo * d_hi : ℕ) : ℝ)))
    let S3 : ℝ := ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_hi E z₀ z,
      (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
        ((((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ) -
          (H : ℝ) / ((d_lo * d_hi : ℕ) : ℝ)))
    change |S1 + S2 - S3| ≤ 3 * ((H : ℝ) / (Real.log (X : ℝ)) ^ 2)
    have h_t1 : |S1| ≤ (H : ℝ) / (Real.log (X : ℝ)) ^ 2 := h_disc.1
    have h_t2 : |S2| ≤ (H : ℝ) / (Real.log (X : ℝ)) ^ 2 := h_disc.2.1
    have h_t3 : |S3| ≤ (H : ℝ) / (Real.log (X : ℝ)) ^ 2 := h_disc.2.2
    have h1 := abs_add_le (S1 + S2) (-S3)
    have h2 := abs_add_le S1 S2
    rw [abs_neg] at h1
    rw [sub_eq_add_neg]
    linarith only [h1, h2, h_t1, h_t2, h_t3]
  have h_Az_lb :
      (H : ℝ) * (riMainLower D_lo z₀ * riBoxRoughMainUpper D_hi E z₀ z +
          riMainUpper D_lo z₀ * riBoxRoughMainLower D_hi E z₀ z -
          riMainUpper D_lo z₀ * riBoxRoughMainUpper D_hi E z₀ z) -
        3 * ((H : ℝ) / (Real.log (X : ℝ)) ^ 2) ≤
      ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)).card : ℝ) := by
    have h_abs := (abs_le.mp h_disc_sum).1
    have h_eq :
        ((∑ d_lo ∈ riLowerSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_hi E z₀ z,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
              ((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ)) +
          (∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughLowerSet D_hi E z₀ z,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
              ((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ)) -
          (∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_hi E z₀ z,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
              ((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ))) -
          (H : ℝ) * (riMainLower D_lo z₀ * riBoxRoughMainUpper D_hi E z₀ z +
            riMainUpper D_lo z₀ * riBoxRoughMainLower D_hi E z₀ z -
            riMainUpper D_lo z₀ * riBoxRoughMainUpper D_hi E z₀ z) =
        (∑ d_lo ∈ riLowerSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_hi E z₀ z,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
              ((((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ) -
                (H : ℝ) / ((d_lo * d_hi : ℕ) : ℝ)))) +
          (∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughLowerSet D_hi E z₀ z,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
              ((((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ) -
                (H : ℝ) / ((d_lo * d_hi : ℕ) : ℝ)))) -
          (∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_hi E z₀ z,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
              ((((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ) -
                (H : ℝ) / ((d_lo * d_hi : ℕ) : ℝ)))) := by
      rw [← h_fact_A.2]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    linarith only [h_split_A.1, h_abs, h_eq]
  have hlogy_eq : Real.log y = (100 / 137 : ℝ) * Real.log D_hi := by
    dsimp [y]; exact Real.log_rpow hD_hi_pos _
  have h_shell_prime_ub : ∀ k ∈ Finset.range (Nat.log 2 (y_nat + 1) + 1),
      let P_lo : ℕ := max z (2 ^ k)
      let P_hi : ℕ := min (2 * 2 ^ k) (y_nat + 1)
      let D_P : ℝ := D_hi / (2 * (P_lo : ℝ))
      ∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
          (1 - Real.log (p : ℝ) / Real.log y) *
            (((A.filter (p ∣ ·)).filter (fun m ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ m)).card : ℝ) ≤
        |∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
            (1 - Real.log (p : ℝ) / Real.log y) *
              ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                  ((((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ) -
                    (H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ)))| +
          (H : ℝ) * ∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
            (1 - Real.log (p : ℝ) / Real.log y) *
              (riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z / (p : ℝ)) := by
    intro k _ P_lo P_hi D_P
    by_cases hne : (P_hi.primesBelow \ P_lo.primesBelow).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hp₀_s := Finset.mem_sdiff.mp hp₀
      have hp₀_lt : p₀ < P_hi := (Nat.mem_primesBelow.mp hp₀_s.1).1
      have hp₀_pr := (Nat.mem_primesBelow.mp hp₀_s.1).2
      have hp₀_ge : P_lo ≤ p₀ := by
        by_contra hlt; exact hp₀_s.2 (Nat.mem_primesBelow.mpr ⟨lt_of_not_ge hlt, hp₀_pr⟩)
      have hP_pos : 1 ≤ P_lo := le_trans (by omega : 1 ≤ z) (le_max_left _ _)
      have hP_le_y : P_lo ≤ y_nat :=
        Nat.lt_succ_iff.mp (lt_of_le_of_lt hp₀_ge (lt_of_lt_of_le hp₀_lt (min_le_right _ _)))
      obtain ⟨hDP1, hE_DP, _, _⟩ := hDP_bounds P_lo hP_pos hP_le_y
      have h_p_le : ∀ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
          (1 - Real.log (p : ℝ) / Real.log y) *
              (((A.filter (p ∣ ·)).filter (fun m ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ m)).card : ℝ) ≤
            (1 - Real.log (p : ℝ) / Real.log y) *
              ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                  ((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ) := by
        intro p hp
        have hp_s := Finset.mem_sdiff.mp hp
        have hp_lt : p < P_hi := (Nat.mem_primesBelow.mp hp_s.1).1
        have hp_pr := (Nat.mem_primesBelow.mp hp_s.1).2
        have hp_ge_Plo : P_lo ≤ p := by
          by_contra hlt; exact hp_s.2 (Nat.mem_primesBelow.mpr ⟨lt_of_not_ge hlt, hp_pr⟩)
        have hzp : z ≤ p := le_trans (le_max_left _ _) hp_ge_Plo
        have hp_le_y : (p : ℝ) ≤ y := by
          have hp_le_ynat : p ≤ y_nat := Nat.lt_succ_iff.mp (lt_of_lt_of_le hp_lt (min_le_right _ _))
          exact (by exact_mod_cast hp_le_ynat : (p : ℝ) ≤ (y_nat : ℝ)).trans (Nat.floor_le (by positivity))
        have hlogD_pos : 0 < Real.log D_hi := Real.log_pos hD_hi_gt1
        have hlogy_pos : 0 < Real.log y := by rw [hlogy_eq]; positivity
        have h_wt_nn : 0 ≤ 1 - Real.log (p : ℝ) / Real.log y := by
          have : Real.log (p : ℝ) ≤ Real.log y := Real.log_le_log (by exact_mod_cast hp_pr.pos) hp_le_y
          have : Real.log (p : ℝ) / Real.log y ≤ 1 := (div_le_one hlogy_pos).mpr this
          linarith only [this]
        let A_p := (A.filter (p ∣ ·)).image (fun m ↦ m / p)
        have hAp_pos : ∀ n ∈ A_p, 0 < n := by
          intro n hn
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
          have hm_f := Finset.mem_filter.mp hm
          have hm_pos : 0 < m := hA_pos m hm_f.1
          exact Nat.div_pos (Nat.le_of_dvd hm_pos hm_f.2) hp_pr.pos
        have h_up := (product_sieve_split_bounds A_p hAp_pos hD_lo_ge1 hz₀D_lo hDP1 hE_ge hz₀_2 hz₀z hE_DP).2
        rw [card_image_div_filter_rough_eq A hp_pr hzp]
        refine mul_le_mul_of_nonneg_left (h_up.trans_eq ?_) h_wt_nn
        refine Finset.sum_congr rfl fun d_lo _ ↦ Finset.sum_congr rfl fun d_hi _ ↦ ?_
        rw [card_image_div_filter_dvd_eq A hp_pr.pos]
        simp only [mul_assoc]
      have h_sum1 := Finset.sum_le_sum h_p_le
      have h_split_disc :
          ∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
              (1 - Real.log (p : ℝ) / Real.log y) *
                ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                  (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                    ((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ) =
            (∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
              (1 - Real.log (p : ℝ) / Real.log y) *
                ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                  (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                    ((((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ) -
                      (H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ)))) +
            (H : ℝ) * ∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
              (1 - Real.log (p : ℝ) / Real.log y) *
                (riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z / (p : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have h_fp := (product_sieve_main_term_factorization ((H : ℝ) / (p : ℝ)) D_lo D_P E z₀ z).1
        have h_eq1 :
            ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                  ((H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ)) =
              (H : ℝ) * (riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z / (p : ℝ)) := by
          calc ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                  (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                    ((H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ))
              = ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                  (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                    (((H : ℝ) / (p : ℝ)) / ((d_lo * d_hi : ℕ) : ℝ)) := by
                  refine Finset.sum_congr rfl fun d_lo _ ↦ Finset.sum_congr rfl fun d_hi _ ↦ ?_
                  push_cast; rw [div_div, mul_assoc]; ring
            _ = ((H : ℝ) / (p : ℝ)) * riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z := h_fp
            _ = (H : ℝ) * (riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z / (p : ℝ)) := by ring
        have h_sub_sum :
            (∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                  ((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ)) -
              (H : ℝ) * (riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z / (p : ℝ)) =
            ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                ((((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ) -
                  (H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ))) := by
          rw [← h_eq1]
          simp only [mul_sub, Finset.sum_sub_distrib]
        have h_alg_p :
            (1 - Real.log (p : ℝ) / Real.log y) *
                (∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                  (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                    ((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ)) =
              (1 - Real.log (p : ℝ) / Real.log y) *
                ((∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                  (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                    ((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ)) -
                  (H : ℝ) * (riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z / (p : ℝ))) +
                (H : ℝ) * ((1 - Real.log (p : ℝ) / Real.log y) *
                  (riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z / (p : ℝ))) := by ring
        rw [h_sub_sum] at h_alg_p
        exact h_alg_p
      linarith only [h_sum1, h_split_disc,
        le_abs_self (∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
          (1 - Real.log (p : ℝ) / Real.log y) *
            ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                ((((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ) -
                  (H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ))))]
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hempty, Finset.sum_empty, Finset.sum_empty, Finset.sum_empty, abs_zero, zero_add, mul_zero]
  have h_sum_prime_ub :
      (1000 / 645 : ℝ) * ∑ p ∈ (y_nat + 1).primesBelow \ z.primesBelow,
          (1 - Real.log (p : ℝ) / Real.log y) *
            (((A.filter (p ∣ ·)).filter (fun m ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ m)).card : ℝ) ≤
        2 * ((H : ℝ) / (Real.log (X : ℝ)) ^ 2) +
          (H : ℝ) * ((1000 / 645 : ℝ) * ∑ k ∈ Finset.range (Nat.log 2 (y_nat + 1) + 1),
            let P_lo : ℕ := max z (2 ^ k)
            let P_hi : ℕ := min (2 * 2 ^ k) (y_nat + 1)
            let D_P : ℝ := D_hi / (2 * (P_lo : ℝ))
            ∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
              (1 - Real.log (p : ℝ) / Real.log y) *
                (riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z / (p : ℝ))) := by
    rw [sum_sdiff_eq_sum_dyadic_shells z y_nat]
    have h_s1 := Finset.sum_le_sum h_shell_prime_ub
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h_s1
    have h_rich' :
        ∑ k ∈ Finset.range (Nat.log 2 (y_nat + 1) + 1),
          (let P_lo : ℕ := max z (2 ^ k)
           let P_hi : ℕ := min (2 * 2 ^ k) (y_nat + 1)
           let D_P : ℝ := D_hi / (2 * (P_lo : ℝ))
           |∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
              (1 - Real.log (p : ℝ) / Real.log y) *
                ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                  (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                    ((((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ) -
                      (H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ)))|) ≤
          (H : ℝ) / (Real.log (X : ℝ)) ^ 2 := h_rich
    have h_s2 : (1000 / 645 : ℝ) * ((H : ℝ) / (Real.log (X : ℝ)) ^ 2) ≤
        2 * ((H : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
      have h_nn : 0 ≤ (H : ℝ) / (Real.log (X : ℝ)) ^ 2 := by positivity
      linarith only [h_nn]
    let S_disc : ℝ := ∑ k ∈ Finset.range (Nat.log 2 (y_nat + 1) + 1),
      (let P_lo : ℕ := max z (2 ^ k)
       let P_hi : ℕ := min (2 * 2 ^ k) (y_nat + 1)
       let D_P : ℝ := D_hi / (2 * (P_lo : ℝ))
       |∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
          (1 - Real.log (p : ℝ) / Real.log y) *
            ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                ((((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ) -
                  (H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ)))|)
    let S_main : ℝ := ∑ k ∈ Finset.range (Nat.log 2 (y_nat + 1) + 1),
      (let P_lo : ℕ := max z (2 ^ k)
       let P_hi : ℕ := min (2 * 2 ^ k) (y_nat + 1)
       let D_P : ℝ := D_hi / (2 * (P_lo : ℝ))
       ∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
         (1 - Real.log (p : ℝ) / Real.log y) *
           (riMainUpper D_lo z₀ * riBoxRoughMainUpper D_P E z₀ z / (p : ℝ)))
    have h_rich'' : S_disc ≤ (H : ℝ) / (Real.log (X : ℝ)) ^ 2 := h_rich'
    have h_s1'' :
        ∑ k ∈ Finset.range (Nat.log 2 (y_nat + 1) + 1),
          (let P_lo : ℕ := max z (2 ^ k)
           let P_hi : ℕ := min (2 * 2 ^ k) (y_nat + 1)
           let D_P : ℝ := D_hi / (2 * (P_lo : ℝ))
           ∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
             (1 - Real.log (p : ℝ) / Real.log y) *
               (((A.filter (p ∣ ·)).filter (fun m ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ m)).card : ℝ)) ≤
          S_disc + (H : ℝ) * S_main := h_s1
    have h_s1' :
        ∑ k ∈ Finset.range (Nat.log 2 (y_nat + 1) + 1),
          (let P_lo : ℕ := max z (2 ^ k)
           let P_hi : ℕ := min (2 * 2 ^ k) (y_nat + 1)
           let D_P : ℝ := D_hi / (2 * (P_lo : ℝ))
           ∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
             (1 - Real.log (p : ℝ) / Real.log y) *
               (((A.filter (p ∣ ·)).filter (fun m ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ m)).card : ℝ)) ≤
          (H : ℝ) / (Real.log (X : ℝ)) ^ 2 + (H : ℝ) * S_main := by
      linarith only [h_s1'', h_rich'']
    have h_s3 := mul_le_mul_of_nonneg_left h_s1' (by norm_num : (0 : ℝ) ≤ 1000 / 645)
    have h_alg : ∀ a b c d : ℝ, a * (b + c * d) = a * b + c * (a * d) := fun a b c d ↦ by ring
    rw [h_alg] at h_s3
    linarith only [h_s3, h_s2]
  have h_H_net := mul_le_mul_of_nonneg_left h_net (Nat.cast_nonneg H)
  have h_richert_lb :
      (H : ℝ) * ((1 / 2000 : ℝ) * mertensProd z) - 5 * ((H : ℝ) / (Real.log (X : ℝ)) ^ 2) ≤
        ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)).card : ℝ) -
          (1 / (645 / 1000 : ℝ)) * ∑ p ∈ (y_nat + 1).primesBelow \ z.primesBelow,
            (1 - Real.log (p : ℝ) / Real.log y) *
              (((A.filter (p ∣ ·)).filter (fun m ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ m)).card : ℝ) := by
    have h_inv : (1 / (645 / 1000 : ℝ)) = 1000 / 645 := by norm_num
    rw [h_inv]
    linarith only [h_Az_lb, h_sum_prime_ub, h_H_net]
  have h_mert_z_lb : c_M / Real.log (X : ℝ) ≤ mertensProd z := by
    have h_nm := hNm z hz_Nm
    have hz_le_X : (z : ℝ) ≤ (X : ℝ) := by
      calc (z : ℝ) ≤ D_hi ^ (1 / 4 : ℝ) := hz_ub
        _ = (X : ℝ) ^ (585 / 4000 : ℝ) := by dsimp [D_hi]; rw [← Real.rpow_mul hX_pos.le]; norm_num
        _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    have h_logz_le_X : Real.log (z : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by linarith only [hz_10000]) hz_le_X
    rw [div_le_iff₀ hlogX_pos, mul_comm]
    have h_Vz_nn : 0 ≤ mertensProd z := (mertensProd_pos_buchstab_and_ri_sandwich.1 z).le
    exact h_nm.trans (mul_le_mul_of_nonneg_right h_logz_le_X h_Vz_nn)
  have h_main_H_lb : (c_M / 2000 : ℝ) * ((H : ℝ) / Real.log (X : ℝ)) ≤
      (H : ℝ) * ((1 / 2000 : ℝ) * mertensProd z) := by
    have h1 := mul_le_mul_of_nonneg_left h_mert_z_lb (mul_nonneg (Nat.cast_nonneg H) (by norm_num : (0 : ℝ) ≤ 1 / 2000))
    linarith only [h1,
      show (H : ℝ) * (1 / 2000 : ℝ) * (c_M / Real.log (X : ℝ)) =
        (c_M / 2000 : ℝ) * ((H : ℝ) / Real.log (X : ℝ)) by ring,
      show (H : ℝ) * (1 / 2000 : ℝ) * mertensProd z =
        (H : ℝ) * ((1 / 2000 : ℝ) * mertensProd z) by ring]
  have h_bad :
      ((A.filter (fun m ↦ ∃ p ∈ (y_nat + 1).primesBelow \ z.primesBelow, p ^ 2 ∣ m)).card : ℝ) ≤
        2 * (H : ℝ) / (z : ℝ) + (y_nat : ℝ) :=
    card_Ioc_exists_prime_sq_dvd_le X H (y_nat := y_nat) hz_2
  have h_err' :
      5 * ((H : ℝ) / (Real.log (X : ℝ)) ^ 2) + (2 * (H : ℝ) / (z : ℝ) + (y_nat : ℝ)) <
        ((c_M - 2000 * c) / 2000) * ((H : ℝ) / Real.log (X : ℝ)) := h_err
  have h_gt_bad :
      ((A.filter (fun m ↦ ∃ p ∈ (y_nat + 1).primesBelow \ z.primesBelow, p ^ 2 ∣ m)).card : ℝ) +
        c * ((H : ℝ) / Real.log (X : ℝ)) <
        ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)).card : ℝ) -
          (1 / (645 / 1000 : ℝ)) * ∑ p ∈ (y_nat + 1).primesBelow \ z.primesBelow,
            (1 - Real.log (p : ℝ) / Real.log y) *
              (((A.filter (p ∣ ·)).filter (fun m ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ m)).card : ℝ) := by
    have h_split : ((c_M - 2000 * c) / 2000) * ((H : ℝ) / Real.log (X : ℝ)) =
        (c_M / 2000) * ((H : ℝ) / Real.log (X : ℝ)) - c * ((H : ℝ) / Real.log (X : ℝ)) := by ring
    rw [h_split] at h_err'
    linarith only [h_bad, h_err', h_main_H_lb, h_richert_lb]
  have hy_gt1 : 1 < y := Real.one_lt_rpow hD_hi_gt1 (by norm_num)
  have hlog_m : ∀ m ∈ A, Real.log (m : ℝ) < (((2 + 1 : ℕ) : ℝ) - (645 / 1000 : ℝ)) * Real.log y := by
    intro m hm
    have hm_i := Finset.mem_Ioc.mp hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hA_pos m hm
    have h_sqrt_le : 2 * Real.sqrt (X : ℝ) ≤ (X : ℝ) - 1 := by
      have h1 : (1000 : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast hX1M
      nlinarith only [h1, Real.sq_sqrt hX_pos.le]
    have hm_le_2X : (m : ℝ) ≤ 2 * (X : ℝ) := by
      have h1 : (m : ℝ) ≤ (X : ℝ) + (H : ℝ) := by exact_mod_cast hm_i.2
      have hfl : (⌊2 * Real.sqrt (X : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := Nat.floor_le (by positivity)
      have hH_eq : (H : ℝ) = (⌊2 * Real.sqrt (X : ℝ)⌋₊ : ℝ) + 1 := by dsimp [H]; push_cast; ring
      linarith only [h1, hfl, hH_eq, h_sqrt_le]
    have h_l2 : Real.log 2 < (5 / 1000 : ℝ) * Real.log (X : ℝ) := by
      have : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
      linarith only [this, hlogX_100k]
    calc Real.log (m : ℝ) ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log hm_pos hm_le_2X
      _ = Real.log 2 + Real.log (X : ℝ) := Real.log_mul (by norm_num) hX_pos.ne'
      _ < (1005 / 1000 : ℝ) * Real.log (X : ℝ) := by linarith only [h_l2]
      _ ≤ (((2 + 1 : ℕ) : ℝ) - (645 / 1000 : ℝ)) * Real.log y := by
        rw [hlogy_eq, hlogDhi_eq]; norm_num; linarith only [hlogX_pos]
  have h_sum := (exists_mem_primeFactorsList_length_le_of_richert_sum A hA_ge1 hz_2
    (by norm_num) hy_gt1 hlog_m).1
  have h_count := richert_sum_le_card_sq_dvd_add_card_support A hA_ge1 hz_2
    (by norm_num) hy_gt1 hlog_m
  rw [h_sum] at h_count
  change c * ((H : ℝ) / Real.log (X : ℝ)) < ((richertSupport A 2 z (645 / 1000) y).card : ℝ)
  exact lt_of_add_lt_add_left (h_gt_bad.trans_le h_count)

/-- **A2_04c.1 (Unconditional `P₂` in Every Sufficiently Large Square-Root Interval `(X, X + ⌊2√X⌋₊ + 1]`)**:
For all sufficiently large `X : ℕ`, there exists `m ∈ Finset.Ioc X (X + ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1)`
with `m.primeFactorsList.length ≤ 2` (a prime or semiprime). -/
theorem eventually_exists_P2_in_sqrt_interval :
    ∀ᶠ X : ℕ in Filter.atTop,
      ∃ m ∈ Finset.Ioc X (X + ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1),
        m.primeFactorsList.length ≤ 2 := by
  have hc : 0 < Real.exp (-Real.eulerMascheroniConstant) / 4000 := by positivity
  filter_upwards [eventually_lt_card_richertP2Support_in_sqrt_interval hc] with X hcard
  let H := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
  let A := Finset.Ioc X (X + H)
  have hpos : (0 : ℝ) < ((richertP2WindowSupport X A).card : ℝ) := by
    simpa only [zero_mul] using hcard
  obtain ⟨m, hm⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  have hm := mem_richertP2WindowSupport_iff.mp hm
  exact ⟨m, by simpa only [A, H, Nat.add_assoc] using hm.1, hm.2.2.2.2⟩

/-- The same unconditional support count in every sufficiently large prime-start Andrica window. -/
theorem eventually_lt_card_richertP2Support_in_counterexampleInterval {c : ℝ}
    (hc : c < Real.exp (-Real.eulerMascheroniConstant) / 4000) :
    ∀ᶠ n : ℕ in Filter.atTop,
      c * (((counterexampleInterval n).card : ℝ) / Real.log (nthPrime n : ℝ)) <
        ((richertP2WindowSupport (nthPrime n) (counterexampleInterval n)).card : ℝ) := by
  have ht : Filter.Tendsto nthPrime Filter.atTop Filter.atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  filter_upwards [ht.eventually (eventually_lt_card_richertP2Support_in_sqrt_interval hc)] with n hn
  rw [card_counterexampleInterval, counterexampleInterval, counterexampleUpper_eq]
  simpa only [Nat.add_assoc, Nat.add_comm 1] using hn

/-- **A2_04c.2 (Unconditional `P₂` in Every Sufficiently Large Andrica Window)**:
For all sufficiently large `n : ℕ`, the Andrica window `counterexampleInterval n` contains an
almost-prime `P₂` (`m.primeFactorsList.length ≤ 2`) — unconditional, zero exceptional set. -/
theorem eventually_exists_P2_in_counterexampleInterval :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ m ∈ counterexampleInterval n, m.primeFactorsList.length ≤ 2 := by
  have h_tend : Filter.Tendsto nthPrime Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ Nat.le_trans (Nat.le_add_right n 2) (Nat.add_two_le_nth_prime n))
      Filter.tendsto_id
  refine (h_tend.eventually eventually_exists_P2_in_sqrt_interval).mono fun n hn ↦ ?_
  rw [counterexampleInterval, counterexampleUpper_eq]
  simpa only [show nthPrime n + 1 + ⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ =
    nthPrime n + ⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ + 1 by omega] using hn

end Andrica
