import Andrica.DoubleCancelShortIntervalVaughan
import Andrica.AllScaleSawtoothAndDisjointCofactors
import Andrica.UnscaledWheel210NineSixteenthsGateway

/-!
# Task `T148` — `genVaughanBeta` Rough/Mixed Trichotomy, Zero-Loss `H / u ≤ |J_u|` Width, Zone-`k` Separation & `113/200` Slack

Isolated Neon proof task (`Andrica/Tasks/T148_DoubleCancelBetaTrichotomyAndSlack.lean`).
Read `research/mathlib_kb/INDEX.md`, `research/mathlib_kb/04_discovered_patterns.md`,
`Andrica/DoubleZeroBoundaryVaughanIdentity.lean` (`doubleCancelMoebiusWeight`),
`Andrica/ZeroSumBoundaryVaughanIdentity.lean` (`genVaughanBeta`),
`Andrica/AllScaleSawtoothAndDisjointCofactors.lean` (`cofactor_upper_div_le_lower_div_below_div_span`), and
`Andrica/UnscaledWheel210NineSixteenthsGateway.lean` (`rpow_nine_sixteenths_le_div_thirteen_twenty_thirds`) first!

Establishes four exact structural lemmas for Wave 33:
1. `genVaughanBeta_doubleCancel_eq_one_of_lt_minFac`:
   Whenever `2 ≤ V_top < v.minFac`, `genVaughanBeta (doubleCancelMoebiusWeight V_top) v = 1`
   (hint: any divisor `a ∣ v` has `a = 1` or `v.minFac ≤ a`, and for `a > V_top` with `a ≠ 2 * V_top` — note
   `2 * V_top` is even while `v.minFac > V_top ≥ 2` implies `v` is odd so `2 * V_top ∤ v`! — `doubleCancelMoebiusWeight V_top a = 0`).
2. `genVaughanBeta_doubleCancel_eq_zero_of_mul_smooth_rough`:
   Whenever `2 ≤ V_top`, `1 < s < V_top`, and `r = 1 ∨ V_top < r.minFac`,
   `genVaughanBeta (doubleCancelMoebiusWeight V_top) (s * r) = 0` (mixed smooth-rough annihilation!).
3. `card_cofactor_window_ge_span_div_and_witness_sep`:
   Zero-rounding-loss window width `andricaSpan n / u ≤ (Ioc (p_n / u) (U_n / u)).card` (`for all n, u`)
   AND `≥ k^2 * (u₂ - u₁)` inter-block witness separation in Zone `k` below `⌊p_n / H⌋`.
4. `rpow_hundred_thirteen_two_hundredths_le_div_thirteen_twenty_thirds`:
   Tightens `T124`'s unscaled `Wheel-210` exponent from `9 / 16 = 0.5625` to `113 / 200 = 0.5650` (`slack +1/4600`).

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma coprime_of_lt_minFac {a r : ℕ} (ha : 1 ≤ a) (har : a < r.minFac) :
    Nat.Coprime a r := by
  by_contra hnc
  have hg1 : a.gcd r ≠ 1 := hnc
  have hg0 : a.gcd r ≠ 0 := by
    intro h0
    have ha0 : a = 0 := (Nat.gcd_eq_zero_iff.mp h0).1
    omega
  set q := (a.gcd r).minFac
  have hq_prime : Nat.Prime q := Nat.minFac_prime hg1
  have hq_dvd_g : q ∣ a.gcd r := Nat.minFac_dvd (a.gcd r)
  have hq_dvd_a : q ∣ a := dvd_trans hq_dvd_g (Nat.gcd_dvd_left a r)
  have hq_dvd_r : q ∣ r := dvd_trans hq_dvd_g (Nat.gcd_dvd_right a r)
  have hr_le_q : r.minFac ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_r
  have hq_le_a : q ≤ a := Nat.le_of_dvd ha hq_dvd_a
  omega

/-- **T148.1 (`V_top`-Rough Unit Identity for `genVaughanBeta`)**:
For `2 ≤ V_top` and `V_top < v.minFac`, `genVaughanBeta (doubleCancelMoebiusWeight V_top) v = 1`. -/
theorem genVaughanBeta_doubleCancel_eq_one_of_lt_minFac {V_top v : ℕ}
    (hVt : 2 ≤ V_top) (hrough : V_top < v.minFac) :
    genVaughanBeta (doubleCancelMoebiusWeight V_top) v = 1 := by
  have hv0 : v ≠ 0 := by
    intro h0
    subst h0
    simp only [Nat.minFac_zero] at hrough
    omega
  have hv1 : v ≠ 1 := by
    intro h1
    subst h1
    simp only [Nat.minFac_one] at hrough
    omega
  unfold genVaughanBeta
  simp only [hv1, ↓reduceIte, sub_zero]
  have h1_mem : (1 : ℕ) ∈ v.divisors := Nat.mem_divisors.mpr ⟨one_dvd v, hv0⟩
  have hzero : ∀ a ∈ v.divisors, a ∉ ({1} : Finset ℕ) →
      doubleCancelMoebiusWeight V_top a = 0 := by
    intro a ha ha1
    rw [Finset.mem_singleton] at ha1
    have ha_pos : 1 ≤ a := Nat.pos_of_mem_divisors ha
    have ha2 : 2 ≤ a := by omega
    have ha_dvd : a ∣ v := Nat.dvd_of_mem_divisors ha
    have hv_le_a : v.minFac ≤ a := Nat.minFac_le_of_dvd ha2 ha_dvd
    have hVt_lt_a : V_top < a := lt_of_lt_of_le hrough hv_le_a
    have hne_2V : a ≠ 2 * V_top := by
      intro h2V
      have h2_dvd_v : 2 ∣ v := dvd_trans ⟨V_top, h2V⟩ ha_dvd
      have hv_le_2 : v.minFac ≤ 2 := Nat.minFac_le_of_dvd (le_refl 2) h2_dvd_v
      omega
    unfold doubleCancelMoebiusWeight
    have hnot1 : ¬(1 ≤ a ∧ a < V_top) := fun h ↦ by omega
    have hnot2 : a ≠ V_top := by omega
    simp [hnot1, hnot2, hne_2V]
  rw [← Finset.sum_subset (Finset.singleton_subset_iff.mpr h1_mem) hzero, Finset.sum_singleton]
  unfold doubleCancelMoebiusWeight
  have hlt1 : 1 < V_top := by omega
  simp [hlt1]

/-- **T148.2 (Mixed Smooth-Rough Annihilation for `genVaughanBeta`)**:
For `2 ≤ V_top`, `1 < s < V_top`, and `r = 1 ∨ V_top < r.minFac`,
`genVaughanBeta (doubleCancelMoebiusWeight V_top) (s * r) = 0`. -/
theorem genVaughanBeta_doubleCancel_eq_zero_of_mul_smooth_rough {V_top s r : ℕ}
    (hVt : 2 ≤ V_top) (hs1 : 1 < s) (hs_lt : s < V_top)
    (hr : r = 1 ∨ V_top < r.minFac) :
    genVaughanBeta (doubleCancelMoebiusWeight V_top) (s * r) = 0 := by
  have hr_pos : 1 ≤ r := by
    rcases hr with rfl | hr_lt
    · exact le_refl 1
    · by_contra hr0
      have hr_eq0 : r = 0 := by omega
      subst hr_eq0
      simp only [Nat.minFac_zero] at hr_lt
      omega
  have hs0 : s ≠ 0 := by omega
  have hr0 : r ≠ 0 := by omega
  have hsr0 : s * r ≠ 0 := Nat.mul_ne_zero hs0 hr0
  have hsr1 : s * r ≠ 1 := by nlinarith
  unfold genVaughanBeta
  simp only [hsr1, ↓reduceIte, sub_zero]
  have hsub : s.divisors ⊆ (s * r).divisors := by
    intro a ha
    rw [Nat.mem_divisors] at ha ⊢
    exact ⟨dvd_mul_of_dvd_left ha.1 r, hsr0⟩
  have hzero : ∀ a ∈ (s * r).divisors, a ∉ s.divisors →
      doubleCancelMoebiusWeight V_top a = 0 := by
    intro a ha ha_not_s
    rw [Nat.mem_divisors] at ha
    have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero (fun h0 ↦ hsr0 (by simpa [h0] using ha.1))
    have ha_dvd_sr : a ∣ s * r := ha.1
    have ha_not_dvd_s : ¬(a ∣ s) := fun h ↦ ha_not_s (Nat.mem_divisors.mpr ⟨h, hs0⟩)
    have hge_Vt : V_top ≤ a := by
      by_contra hlt_Vt
      push Not at hlt_Vt
      rcases hr with rfl | hr_lt
      · simp only [mul_one] at ha_dvd_sr
        exact ha_not_dvd_s ha_dvd_sr
      · have hcop : Nat.Coprime a r := coprime_of_lt_minFac ha_pos (lt_trans hlt_Vt hr_lt)
        exact ha_not_dvd_s (hcop.dvd_of_dvd_mul_right ha_dvd_sr)
    have hne_Vt : a ≠ V_top := by
      intro hVt_eq
      rw [hVt_eq] at ha_dvd_sr
      have hVt_dvd_s : V_top ∣ s := by
        rcases hr with rfl | hr_lt
        · simpa only [mul_one] using ha_dvd_sr
        · have hcop : Nat.Coprime V_top r := coprime_of_lt_minFac (by omega) hr_lt
          exact hcop.dvd_of_dvd_mul_right ha_dvd_sr
      have hle_s : V_top ≤ s := Nat.le_of_dvd (by omega) hVt_dvd_s
      omega
    have hne_2Vt : a ≠ 2 * V_top := by
      intro h2Vt_eq
      rw [h2Vt_eq] at ha_dvd_sr
      have h2Vt_dvd_s : 2 * V_top ∣ s := by
        rcases hr with rfl | hr_lt
        · simpa only [mul_one] using ha_dvd_sr
        · have hcop2 : Nat.Coprime 2 r := coprime_of_lt_minFac (by omega) (by omega)
          have hcopVt : Nat.Coprime V_top r := coprime_of_lt_minFac (by omega) hr_lt
          exact (hcop2.mul_left hcopVt).dvd_of_dvd_mul_right ha_dvd_sr
      have hle_s : 2 * V_top ≤ s := Nat.le_of_dvd (by omega) h2Vt_dvd_s
      omega
    unfold doubleCancelMoebiusWeight
    have hnot1 : ¬(1 ≤ a ∧ a < V_top) := fun h ↦ by omega
    simp [hnot1, hne_Vt, hne_2Vt]
  rw [← Finset.sum_subset hsub hzero]
  have hsum_eq :
      (∑ a ∈ s.divisors, doubleCancelMoebiusWeight V_top a) =
        ∑ a ∈ s.divisors, (ArithmeticFunction.moebius a : ℝ) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
    have haV : a < V_top :=
      lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors ha)) hs_lt
    unfold doubleCancelMoebiusWeight
    simp [ha1, haV]
  rw [hsum_eq]
  have hμζ :
      ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) = (1 : ArithmeticFunction ℝ) :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  have hval := congr_arg (fun f : ArithmeticFunction ℝ ↦ f s) hμζ
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hval
  have hval' :
      (∑ a ∈ s.divisors, (ArithmeticFunction.moebius a : ℝ)) = if s = 1 then 1 else 0 := by
    simpa using hval
  rw [hval']
  simp [show s ≠ 1 by omega]

/-- **T148.3 (Zero-Loss `H / u ≤ |J_u|` Window Width & Zone-`k` `k^2(u₂ - u₁)` Witness Separation)**:
Every cofactor window has cardinality `≥ andricaSpan n / u` (`zero -1 loss`), and distinct `1 ≤ u₁ < u₂ ≤ p_n / H`
have Zone-`k` witness roots separated by at least `k^2 * (u₂ - u₁)`. -/
theorem card_cofactor_window_ge_span_div_and_witness_sep :
    (∀ n u : ℕ, andricaSpan n / u ≤
      (Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).card) ∧
    (∀ {n u₁ u₂ k : ℕ}, 1 ≤ u₁ → u₁ < u₂ → u₂ ≤ nthPrime n / andricaSpan n →
      ((counterexampleUpper n / u₂ : ℕ) : ℤ) - (k : ℤ) ^ 2 * (u₂ : ℤ) +
        (k : ℤ) ^ 2 * ((u₂ : ℤ) - (u₁ : ℤ)) ≤
        ((nthPrime n / u₁ : ℕ) : ℤ) - (k : ℤ) ^ 2 * (u₁ : ℤ)) := by
  constructor
  · intro n u
    rw [Nat.card_Ioc]
    by_cases hu0 : u = 0
    · subst hu0
      simp
    · have hu_pos : 0 < u := Nat.pos_of_ne_zero hu0
      have hU_eq : counterexampleUpper n = nthPrime n + andricaSpan n := by
        rw [counterexampleUpper_eq]
        unfold andricaSpan
        omega
      have hmul_le : (nthPrime n / u + andricaSpan n / u) * u ≤ counterexampleUpper n := by
        rw [hU_eq, Nat.add_mul]
        exact Nat.add_le_add (Nat.div_mul_le_self (nthPrime n) u)
          (Nat.div_mul_le_self (andricaSpan n) u)
      have hdiv_le : nthPrime n / u + andricaSpan n / u ≤ counterexampleUpper n / u :=
        (Nat.le_div_iff_mul_le hu_pos).mpr hmul_le
      omega
  · intro n u₁ u₂ k hu₁ hlt hu₂
    have hle : counterexampleUpper n / u₂ ≤ nthPrime n / u₁ :=
      cofactor_upper_div_le_lower_div_below_div_span hu₁ hlt hu₂
    have hle_Z : ((counterexampleUpper n / u₂ : ℕ) : ℤ) ≤ ((nthPrime n / u₁ : ℕ) : ℤ) := by
      exact_mod_cast hle
    linarith

/-- **T148.4 (`113 / 200 = 0.5650 > 9 / 16` Unscaled `Wheel-210` Exponent Slack)**:
Improves `T124`'s unscaled `Wheel-210` exponent from `9 / 16` (`D₁ ≈ p_n^{0.4375}`) to `113 / 200`
(`D₁ ≈ p_n^{0.4350}`, using `+1 / 4600` slack below `13 / 23`). -/
theorem rpow_hundred_thirteen_two_hundredths_le_div_thirteen_twenty_thirds {p g : ℕ}
    (hg_lo : 1 ≤ g) (hg_hi : g ≤ 210) (hp_nat : 210 * 211 ≤ p)
    (hp_rpow : (211 : ℝ) ^ (13 / 23 : ℝ) ≤ (p : ℝ) ^ (1 / 4600 : ℝ)) :
    (p : ℝ) ^ (113 / 200 : ℝ) ≤ ((p / g : ℕ) : ℝ) ^ (13 / 23 : ℝ) := by
  have hg_pos : 0 < g := by omega
  have h211_le : 211 ≤ p / g := (Nat.le_div_iff_mul_le hg_pos).mpr (by nlinarith)
  have hp_lt : p < g * (p / g + 1) := Nat.lt_mul_div_succ p hg_pos
  have hp_le_mul : p ≤ 211 * (p / g) := by nlinarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_le_R : (p : ℝ) ≤ 211 * ((p / g : ℕ) : ℝ) := by exact_mod_cast hp_le_mul
  have h1 : (p : ℝ) ^ (13 / 23 : ℝ) ≤ (211 : ℝ) ^ (13 / 23 : ℝ) * ((p / g : ℕ) : ℝ) ^ (13 / 23 : ℝ) := by
    calc (p : ℝ) ^ (13 / 23 : ℝ)
        ≤ (211 * ((p / g : ℕ) : ℝ)) ^ (13 / 23 : ℝ) :=
          Real.rpow_le_rpow hp_pos.le hp_le_R (by norm_num)
      _ = (211 : ℝ) ^ (13 / 23 : ℝ) * ((p / g : ℕ) : ℝ) ^ (13 / 23 : ℝ) :=
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
  have h2 : (p : ℝ) ^ (13 / 23 : ℝ) = (p : ℝ) ^ (1 / 4600 : ℝ) * (p : ℝ) ^ (113 / 200 : ℝ) := by
    rw [← Real.rpow_add hp_pos]
    congr 1
    norm_num
  have h3 : (211 : ℝ) ^ (13 / 23 : ℝ) * (p : ℝ) ^ (113 / 200 : ℝ) ≤
      (p : ℝ) ^ (1 / 4600 : ℝ) * (p : ℝ) ^ (113 / 200 : ℝ) :=
    mul_le_mul_of_nonneg_right hp_rpow (Real.rpow_nonneg hp_pos.le _)
  have h211_pos : (0 : ℝ) < (211 : ℝ) ^ (13 / 23 : ℝ) := by positivity
  exact le_of_mul_le_mul_left (by linarith only [h1, h2, h3]) h211_pos

end Andrica
