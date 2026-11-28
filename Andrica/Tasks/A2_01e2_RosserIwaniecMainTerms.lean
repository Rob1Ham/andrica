import Andrica.MertensProductAsymptotics
import Andrica.RosserIwaniecComb
import Andrica.LinearSieveBarriers
import Mathlib.Data.Nat.Totient

/-!
# Task `A2_01e2` — Rosser–Iwaniec Linear-Sieve Main-Term Asymptotics (`G⁺ ≤ V(Φ⁺ + ε)`, `G⁻ ≥ V(Φ⁻ - ε)`)

Isolated Neon proof task (`Andrica/Tasks/A2_01e2_RosserIwaniecMainTerms.lean`).
Connects `Andrica.MertensProductAsymptotics` (`A2_01a`), `Andrica.RosserIwaniecComb` (`A2_01d`),
and `Andrica.LinearSieveBarriers` (`A2_01e1`) to prove the full Rosser–Iwaniec linear-sieve
main-term bounds for `riMainUpper D z` and `riMainLower D z`.

Establishes:
1. `mertensProd_pos_buchstab_and_ri_sandwich` (`A2_01e2.1`):
   - `∀ z : ℕ, 0 < mertensProd z`
   - Exact telescoping: `∀ {z₀ z : ℕ}, z₀ ≤ z → mertensProd z = mertensProd z₀ - ∑ p ∈ z.primesBelow \ z₀.primesBelow, (1 / (p : ℝ)) * mertensProd p`
   - Exact sign sandwich (via `A = Finset.Icc 1 (∏ p ∈ z.primesBelow, p)` + `ri_siftedCount_bounds`):
     `∀ {D : ℝ} {z : ℕ}, 1 ≤ D → (z : ℝ) ≤ D → riMainLower D z ≤ mertensProd z ∧ mertensProd z ≤ riMainUpper D z`
2. `riMain_asymptotic_barrier_bounds` (`A2_01e2.2` — Main Rosser–Iwaniec Main-Term Theorem):
   For every `ε : ℝ` (`0 < ε`), there exists `Z₀ : ℕ` (`2 ≤ Z₀`) such that for all `z : ℕ`
   (`Z₀ ≤ z`) and all `D : ℝ`:
   - `(z : ℝ) ≤ D → riMainUpper D z ≤ mertensProd z * (riPhiUpper (Real.log D / Real.log (z : ℝ)) + ε)`
   - `(z : ℝ) ^ 2 ≤ D → mertensProd z * (riPhiLower (Real.log D / Real.log (z : ℝ)) - ε) ≤ riMainLower D z`

### Complete 5-Lemma Gap-Free Blueprint
- **Lemma 1 (Non-negativity & Exact `Δ±` Identities)**:
  Put `Δ⁺(D, z) := (riMainUpper D z - mertensProd z) / mertensProd z ≥ 0` and
  `Δ⁻(D, z) := (mertensProd z - riMainLower D z) / mertensProd z ≥ 0`. Subtracting
  `mertensProd z = 1 - ∑_{p < z} (1/p) mertensProd p` from `ri_mainSum_buchstab_recursion` at `z₀ = 2`:
  * `Δ⁺(D, z) = ∑_{p < z, p^3 < D} (V(p) / (p V(z))) Δ⁻(D/p, p) + ∑_{p < z, p^3 ≥ D} V(p) / (p V(z))`
  * `Δ⁻(D, z) = ∑_{p < z} (V(p) / (p V(z))) Δ⁺(D/p, p)`.
- **Lemma 2 (Universal Mertens Ratio & One-Direction Abel Bound)**:
  From `A2_01a.2` + `A2_01a.3`, `∃ C₃ ≥ 1, ∀ 2 ≤ w ≤ z, (log z / log w)(1 - C₃ / log w) ≤ V(w)/V(z) ≤ (log z / log w)(1 + C₃ / log w)`.
  For any continuous antitone `g : [s, s₀] → ℝ≥0`, summing by parts against
  `S(w) = V(w)/V(z) - 1 ≤ (log z / log w - 1) + C₃ log z / (log w)^2` gives:
  `∑_{z₀ ≤ p < z} (V(p) / (p V(z))) g(s_p) ≤ (1/s) ∫_s^{s₀} g(t) dt + (C₃ / log z) g(s) + (2 C₃ / (s log D)) ∫_s^{s₀} t g(t) dt`.
  (For monotone `Φ⁻(t - 1)`, apply this to antitone `1 - Φ⁻(t - 1) ≥ 0` and subtract from `V(z₀)/V(z) - 1`!)
- **Lemma 3 (Universal Fundamental Lemma via Strong Induction on `z` with Damping `W(z) = 2 - B / max(B, log z)`)**:
  Prove `∃ K₀ B ≥ 1, ∀ z ≥ 2, ∀ D, (z ≤ D → Δ⁺(D, z) ≤ K₀ W(z) (riPhiUpper s - 1)) ∧ (z^2 ≤ D → Δ⁻(D, z) ≤ K₀ W(z) (1 - riPhiLower s))`:
  - `z < Z_*`: finite base case (`D > P(Z_*)^3 ⇒ Δ± = 0`; else `s ≤ S_*` bounded, pick `K₀` last).
  - `z ≥ Z_*, s ≥ 10`: `e^{2.3} / 23 + O(1/log z) ≤ 0.53 < 1` contracts immediately.
  - `z ≥ Z_*, s ∈ [2, 10)` (`Δ⁻`) or `[3, 10)` (`Δ⁺`): `W(p) - W(z) ≤ -(B / log z) min((t - s)/s, 1)` on `p ∈ [D^{1/(s+2)}, D^{1/(s+1)})` creates negative gain `-c K₀ B / log z` crushing `+2 K₀ C₄ / log z`!
  - `z ≥ Z_*, s ∈ [1, 3)` (`Δ⁺`): reduce to `z'' = ⌊D^{1/3}⌋` (`s'' ≥ 3`), where `-K₀ W(z) (3 - s)/s` crushes `∑_{z'' < p < z} V(p)/(p V(z)) ≤ (3 - s)/s + O(1/log z)`.
  Corollary: `∀ z ≥ 2, D ≥ z^4, Δ±(D, z) ≤ (K₀ / 20) exp(-(23/10)(s - 4))`.
- **Lemma 4 (Contracting Eigenfunction `(u⁺, u⁻)` with `ρ = 91/100`)**:
  `u⁺(s) := if s < 3 then (3 / s) * exp (-3) else exp (-s)`, `u⁻(s) := exp (-s)` satisfy
  `(1/s) ∫_s^∞ u⁻(t - 1) dt ≤ (91/100) u⁺(s)` (`s ≥ 3`) and `(1/s) ∫_s^∞ u⁺(t - 1) dt ≤ (91/100) u⁻(s)` (`s ≥ 2`, verified on 8 explicit rational subintervals of `[2, 4]`, every box `≤ 0.901 < 0.91`).
- **Lemma 5 (Finite Induction on `n : ℕ`)**:
  Prove `∀ n, ∀ δ > 0, ∃ Z(n, δ) ≥ 2, ∀ z ≥ Z(n, δ), ∀ D, (z ≤ D → G⁺/V ≤ Φ⁺ + A₀ (91/100)^n u⁺ + δ) ∧ (z^2 ≤ D → G⁻/V ≥ Φ⁻ - A₀ (91/100)^n u⁻ - δ)`:
  - Base `n = 0`: from Lemma 3 with `Z(0, δ) = 2`.
  - Step `n → n + 1`: pick `S_* ≥ 10` killing `s ≥ S_*` via Lemma 3; apply `A2_01d.3` at `z₀ = ⌊D^{1/(S_* + 1)}⌋ ≥ Z(n, δ/(4 S_*))`, using `A2_01e1.3` (favorable boundary sign!), Lemma 4 contraction, and `z'' = ⌊D^{1/3}⌋` for `s ∈ [1, 3)`.
  - Finish by choosing `N` with `A₀ (91/100)^N (3 exp (-3)) ≤ ε / 2` and `δ = ε / 2`!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Finset Filter Topology MeasureTheory ArithmeticFunction

/-- Mertens product `V(z) = ∏_{p < z} (1 - 1 / p)`. -/
noncomputable def mertensProd (z : ℕ) : ℝ :=
  ∏ p ∈ z.primesBelow, (1 - 1 / (p : ℝ))

private lemma mertensProd_pos (z : ℕ) : 0 < mertensProd z := by
  unfold mertensProd
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
  have hle : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  linarith

private lemma mertensProd_two : mertensProd 2 = 1 := by
  have hemp : (2 : ℕ).primesBelow = ∅ := by
    ext p
    simp only [Nat.mem_primesBelow, Finset.notMem_empty, iff_false, not_and]
    intro hp hpp; have := hpp.two_le; omega
  simp [mertensProd, hemp]

private lemma primesBelow_succ_eq (k : ℕ) :
    (k + 1).primesBelow = if k.Prime then insert k k.primesBelow else k.primesBelow := by
  ext p
  by_cases hk : k.Prime
  · simp only [hk, ↓reduceIte, Finset.mem_insert, Nat.mem_primesBelow]
    constructor
    · rintro ⟨hp, hpp⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hp) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, hpp⟩
    · rintro (rfl | ⟨hlt, hpp⟩)
      · exact ⟨Nat.lt_succ_self _, hk⟩
      · exact ⟨Nat.lt_succ_of_lt hlt, hpp⟩
  · simp only [hk, ↓reduceIte, Nat.mem_primesBelow]
    constructor
    · rintro ⟨hp, hpp⟩
      have hne : p ≠ k := fun h ↦ hk (h ▸ hpp)
      exact ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hp) hne, hpp⟩
    · rintro ⟨hp, hpp⟩
      exact ⟨Nat.lt_succ_of_lt hp, hpp⟩

private lemma mertensProd_telescoping {z₀ z : ℕ} (hz : z₀ ≤ z) :
    mertensProd z = mertensProd z₀ -
      ∑ p ∈ z.primesBelow \ z₀.primesBelow, (1 / (p : ℝ)) * mertensProd p := by
  induction z, hz using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [primesBelow_succ_eq]
    split_ifs with hkp
    · have hk_not_mem : k ∉ k.primesBelow := by simp [Nat.mem_primesBelow]
      have hk_not_z₀ : k ∉ z₀.primesBelow := by
        simp only [Nat.mem_primesBelow]; rintro ⟨hlt, _⟩; omega
      have hsdiff : insert k k.primesBelow \ z₀.primesBelow =
          insert k (k.primesBelow \ z₀.primesBelow) := by
        ext p; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hp, hnz⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hp, hnz⟩
        · rintro (rfl | ⟨hp, hnz⟩)
          · exact ⟨Or.inl rfl, hk_not_z₀⟩
          · exact ⟨Or.inr hp, hnz⟩
      have hk_not_sdiff : k ∉ k.primesBelow \ z₀.primesBelow := by
        simp [hk_not_mem]
      have hm_succ : mertensProd (k + 1) = (1 - 1 / (k : ℝ)) * mertensProd k := by
        unfold mertensProd
        rw [primesBelow_succ_eq]
        simp only [hkp, ↓reduceIte]
        rw [Finset.prod_insert hk_not_mem]
      rw [hm_succ, hsdiff, Finset.sum_insert hk_not_sdiff, ih]
      ring
    · have hm_succ : mertensProd (k + 1) = mertensProd k := by
        unfold mertensProd
        rw [primesBelow_succ_eq]
        simp only [hkp, ↓reduceIte]
      rw [hm_succ, ih]

private lemma ri_sandwich_of_le {D : ℝ} {z : ℕ} (hD : 1 ≤ D) (hzD : (z : ℝ) ≤ D) :
    riMainLower D z ≤ mertensProd z ∧ mertensProd z ≤ riMainUpper D z := by
  set P := ∏ p ∈ z.primesBelow, p
  have hP_prime : ∀ p ∈ z.primesBelow, p.Prime := fun p hp ↦ (Nat.mem_primesBelow.mp hp).2
  have hP_pf : P.primeFactors = z.primesBelow := Nat.primeFactors_prod hP_prime
  have hP_sq : Squarefree P := by
    have h := Nat.squarefree_prod_primeFactors P
    rwa [hP_pf] at h
  have hP_pos : 0 < P := Nat.pos_of_ne_zero hP_sq.ne_zero
  have hP_real_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
  set A := Finset.Icc 1 P
  have hA : ∀ m ∈ A, 0 < m := fun m hm ↦ (Finset.mem_Icc.mp hm).1
  have hsift := ri_siftedCount_bounds A hA hD hzD
  have h_sift_card :
      ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)).card : ℝ) =
        (P : ℝ) * mertensProd z := by
    have h_filt_eq :
        A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m) = A.filter (P.Coprime ·) := by
      ext m
      simp only [Finset.mem_filter, A, Finset.mem_Icc]
      constructor
      · rintro ⟨hm, hnd⟩
        refine ⟨hm, ?_⟩
        by_contra hnc
        obtain ⟨p, hp, hpP, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
        have hmem : p ∈ z.primesBelow := by
          rw [← hP_pf, Nat.mem_primeFactors]
          exact ⟨hp, hpP, hP_pos.ne'⟩
        exact hnd p hmem hpm
      · rintro ⟨hm, hcop⟩
        refine ⟨hm, fun p hp hpm ↦ ?_⟩
        have hp_prime : p.Prime := (Nat.mem_primesBelow.mp hp).2
        have hpP : p ∣ P := Finset.dvd_prod_of_mem _ hp
        exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp_prime, hpP, hpm⟩ hcop
    have h_card_tot : (A.filter (P.Coprime ·)).card = P.totient := by
      rw [Nat.totient_eq_card_coprime]
      refine Finset.card_bij (fun m _ ↦ m % P) ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, A, Finset.mem_Icc, Finset.mem_range] at hm ⊢
        refine ⟨Nat.mod_lt m hP_pos, ?_⟩
        rcases eq_or_lt_of_le hm.1.2 with rfl | hm_lt
        · simpa [Nat.mod_self] using hm.2
        · rw [Nat.mod_eq_of_lt hm_lt]; exact hm.2
      · intro m₁ hm₁ m₂ hm₂ hmod
        simp only [Finset.mem_filter, A, Finset.mem_Icc] at hm₁ hm₂
        rcases eq_or_lt_of_le hm₁.1.2 with rfl | hm₁_lt <;>
          rcases eq_or_lt_of_le hm₂.1.2 with rfl | hm₂_lt
        · rfl
        · rw [Nat.mod_self, Nat.mod_eq_of_lt hm₂_lt] at hmod
          omega
        · rw [Nat.mod_self, Nat.mod_eq_of_lt hm₁_lt] at hmod
          omega
        · rw [Nat.mod_eq_of_lt hm₁_lt, Nat.mod_eq_of_lt hm₂_lt] at hmod
          exact hmod
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        by_cases hr0 : r = 0
        · subst hr0
          have hP1 : P = 1 := by simpa using hr.2
          refine ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
            by rw [hP1]; simp⟩, by rw [Nat.mod_self]⟩
        · refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hr.1.le⟩, hr.2⟩,
            Nat.mod_eq_of_lt hr.1⟩
    have h_tot_rat : ((P.totient : ℕ) : ℚ) = (P : ℚ) * ∏ p ∈ P.primeFactors, (1 - (p : ℚ)⁻¹) :=
      Nat.totient_eq_mul_prod_factors P
    have h_tot_real : ((P.totient : ℕ) : ℝ) = (P : ℝ) * mertensProd z := by
      have h := congr_arg (Rat.cast : ℚ → ℝ) h_tot_rat
      push_cast at h
      rw [h, hP_pf]
      unfold mertensProd
      congr 1
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [one_div]
    rw [h_filt_eq, h_card_tot, h_tot_real]
  have h_div_card : ∀ d : ℕ, Squarefree d → (∀ p ∈ d.primeFactors, p < z) →
      ((A.filter (d ∣ ·)).card : ℝ) = (P : ℝ) / (d : ℝ) := by
    intro d hd hdz
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
    have hd_pf_sub : d.primeFactors ⊆ z.primesBelow := by
      intro p hp
      exact Nat.mem_primesBelow.mpr ⟨hdz p hp, Nat.prime_of_mem_primeFactors hp⟩
    have hd_dvd_P : d ∣ P := by
      rw [← Nat.prod_primeFactors_of_squarefree hd]
      exact Finset.prod_dvd_prod_of_subset _ _ id hd_pf_sub
    have h_filt_eq : A.filter (d ∣ ·) = (Finset.Icc 1 (P / d)).image (d * ·) := by
      ext m
      simp only [Finset.mem_filter, A, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm1, hmP⟩, k, rfl⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hlt; have hk0 : k = 0 := by omega
          subst hk0; simp at hm1
        · exact Nat.le_div_iff_mul_le hd_pos |>.mpr (by linarith)
      · rintro ⟨k, ⟨hk1, hkP⟩, rfl⟩
        have hdk_le : d * k ≤ P := by
          calc d * k ≤ d * (P / d) := Nat.mul_le_mul_left d hkP
            _ = P := Nat.mul_div_cancel' hd_dvd_P
        exact ⟨⟨Nat.mul_pos hd_pos hk1, hdk_le⟩, dvd_mul_right d k⟩
    have h_card_eq : (A.filter (d ∣ ·)).card = P / d := by
      rw [h_filt_eq, Finset.card_image_of_injective _ (mul_right_injective₀ hd_pos.ne')]
      simp
    rw [h_card_eq]
    have hd_real_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    rw [eq_div_iff hd_real_pos.ne']
    exact_mod_cast Nat.div_mul_cancel hd_dvd_P
  have h_lower_eq :
      (∑ d ∈ riLowerSet D z,
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)) =
        (P : ℝ) * riMainLower D z := by
    unfold riMainLower
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [riLowerSet, Finset.mem_filter] at hd
    rw [h_div_card d hd.2.1 hd.2.2.1]
    ring
  have h_upper_eq :
      (∑ d ∈ riUpperSet D z,
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)) =
        (P : ℝ) * riMainUpper D z := by
    unfold riMainUpper
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [riUpperSet, Finset.mem_filter] at hd
    rw [h_div_card d hd.2.1 hd.2.2.1]
    ring
  rw [h_lower_eq, h_sift_card, h_upper_eq] at hsift
  constructor
  · exact le_of_mul_le_mul_left hsift.1 hP_real_pos
  · exact le_of_mul_le_mul_left hsift.2 hP_real_pos

/-- **A2_01e2.1 (Positivity, Exact Buchstab Telescoping, and Exact Rosser–Iwaniec Sandwich for `V(z)`)**:
`V(z) > 0`, `V(z) = V(z₀) - ∑_{z₀ ≤ p < z} (1/p) V(p)`, and `G⁻(D, z) ≤ V(z) ≤ G⁺(D, z)`
for all `1 ≤ D` and `(z : ℝ) ≤ D`. -/
theorem mertensProd_pos_buchstab_and_ri_sandwich :
    (∀ z : ℕ, 0 < mertensProd z) ∧
    (∀ {z₀ z : ℕ}, z₀ ≤ z →
      mertensProd z = mertensProd z₀ -
        ∑ p ∈ z.primesBelow \ z₀.primesBelow, (1 / (p : ℝ)) * mertensProd p) ∧
    (∀ {D : ℝ} {z : ℕ}, 1 ≤ D → (z : ℝ) ≤ D →
      riMainLower D z ≤ mertensProd z ∧ mertensProd z ≤ riMainUpper D z) :=
  ⟨mertensProd_pos, fun hz ↦ mertensProd_telescoping hz, fun hD hzD ↦ ri_sandwich_of_le hD hzD⟩

/-! ### Lemma 1: Non-negativity & Exact `Δ±` Buchstab Identities -/

private noncomputable def deltaPlus (D : ℝ) (z : ℕ) : ℝ :=
  (riMainUpper D z - mertensProd z) / mertensProd z

private noncomputable def deltaMinus (D : ℝ) (z : ℕ) : ℝ :=
  (mertensProd z - riMainLower D z) / mertensProd z

private lemma deltaPlus_nonneg {D : ℝ} {z : ℕ} (hD : 1 ≤ D) (hzD : (z : ℝ) ≤ D) :
    0 ≤ deltaPlus D z :=
  div_nonneg (sub_nonneg.mpr (ri_sandwich_of_le hD hzD).2) (mertensProd_pos z).le

private lemma deltaMinus_nonneg {D : ℝ} {z : ℕ} (hD : 1 ≤ D) (hzD : (z : ℝ) ≤ D) :
    0 ≤ deltaMinus D z :=
  div_nonneg (sub_nonneg.mpr (ri_sandwich_of_le hD hzD).1) (mertensProd_pos z).le

private lemma riMainUpper_two {D : ℝ} (hD : 1 ≤ D) : riMainUpper D 2 = 1 := by
  have hset : riUpperSet D 2 = {1} := by
    ext d
    simp only [riUpperSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd1, _⟩, hd_sq, hpf, _⟩
      by_contra hne
      have hd_gt1 : 1 < d := by omega
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hd_gt1.ne'
      have hp_lt2 : p < 2 := hpf p (Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩)
      have := hp_prime.two_le
      omega
    · rintro rfl
      refine ⟨⟨le_rfl, Nat.le_floor (by norm_cast)⟩, squarefree_one, ?_, ?_⟩
      · simp
      · intro i hi _; simp [riDescPrimes] at hi
  unfold riMainUpper
  rw [hset, Finset.sum_singleton]
  simp

private lemma riMainLower_two {D : ℝ} (hD : 1 ≤ D) : riMainLower D 2 = 1 := by
  have hset : riLowerSet D 2 = {1} := by
    ext d
    simp only [riLowerSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd1, _⟩, hd_sq, hpf, _⟩
      by_contra hne
      have hd_gt1 : 1 < d := by omega
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hd_gt1.ne'
      have hp_lt2 : p < 2 := hpf p (Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩)
      have := hp_prime.two_le
      omega
    · rintro rfl
      refine ⟨⟨le_rfl, Nat.le_floor (by norm_cast)⟩, squarefree_one, ?_, ?_⟩
      · simp
      · intro i hi _; simp [riDescPrimes] at hi
  unfold riMainLower
  rw [hset, Finset.sum_singleton]
  simp

private lemma deltaPlus_two {D : ℝ} (hD : 1 ≤ D) : deltaPlus D 2 = 0 := by
  simp [deltaPlus, riMainUpper_two hD, mertensProd_two]

private lemma deltaMinus_two {D : ℝ} (hD : 1 ≤ D) : deltaMinus D 2 = 0 := by
  simp [deltaMinus, riMainLower_two hD, mertensProd_two]

private lemma deltaPlus_buchstab {D : ℝ} {z₀ z : ℕ} (hD : 1 ≤ D) (hz₀ : 2 ≤ z₀)
    (hz : z₀ ≤ z) (hzD : (z : ℝ) ≤ D) :
    deltaPlus D z =
      (mertensProd z₀ / mertensProd z) * deltaPlus D z₀ +
      ∑ p ∈ (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ (p : ℝ) ^ 3 < D),
        (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaMinus (D / (p : ℝ)) p +
      ∑ p ∈ (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ ¬ (p : ℝ) ^ 3 < D),
        mertensProd p / ((p : ℝ) * mertensProd z) := by
  have hVz_pos := mertensProd_pos z
  have hVz₀_pos := mertensProd_pos z₀
  have h_rec := (ri_mainSum_buchstab_recursion hD hz₀ hz hzD).1
  have h_tel := mertensProd_telescoping hz
  have h_split_sum :
      ∑ p ∈ z.primesBelow \ z₀.primesBelow, (1 / (p : ℝ)) * mertensProd p =
        (∑ p ∈ (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ (p : ℝ) ^ 3 < D),
          (1 / (p : ℝ)) * mertensProd p) +
        (∑ p ∈ (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ ¬ (p : ℝ) ^ 3 < D),
          (1 / (p : ℝ)) * mertensProd p) := by
    rw [← Finset.sum_filter_add_sum_filter_not (z.primesBelow \ z₀.primesBelow)
      (fun p : ℕ ↦ (p : ℝ) ^ 3 < D)]
  have h_num :
      riMainUpper D z - mertensProd z =
        (riMainUpper D z₀ - mertensProd z₀) +
        (∑ p ∈ (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ (p : ℝ) ^ 3 < D),
          (1 / (p : ℝ)) * (mertensProd p - riMainLower (D / (p : ℝ)) p)) +
        (∑ p ∈ (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ ¬ (p : ℝ) ^ 3 < D),
          (1 / (p : ℝ)) * mertensProd p) := by
    rw [h_rec, h_tel, h_split_sum]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  unfold deltaPlus
  rw [h_num, add_div, add_div]
  congr 1
  · congr 1
    · field_simp [hVz_pos.ne', hVz₀_pos.ne']
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        have hp_mem := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
        exact_mod_cast (Nat.mem_primesBelow.mp hp_mem).2.pos
      have hVp_pos := mertensProd_pos p
      unfold deltaMinus
      field_simp [hVz_pos.ne', hp_pos.ne', hVp_pos.ne']
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      have hp_mem := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
      exact_mod_cast (Nat.mem_primesBelow.mp hp_mem).2.pos
    field_simp [hVz_pos.ne', hp_pos.ne']

private lemma deltaMinus_buchstab {D : ℝ} {z₀ z : ℕ} (hD : 1 ≤ D) (hz₀ : 2 ≤ z₀)
    (hz : z₀ ≤ z) (hzD : (z : ℝ) ≤ D) :
    deltaMinus D z =
      (mertensProd z₀ / mertensProd z) * deltaMinus D z₀ +
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
        (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaPlus (D / (p : ℝ)) p := by
  have hVz_pos := mertensProd_pos z
  have hVz₀_pos := mertensProd_pos z₀
  have h_rec := (ri_mainSum_buchstab_recursion hD hz₀ hz hzD).2
  have h_tel := mertensProd_telescoping hz
  have h_num :
      mertensProd z - riMainLower D z =
        (mertensProd z₀ - riMainLower D z₀) +
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (1 / (p : ℝ)) * (riMainUpper (D / (p : ℝ)) p - mertensProd p) := by
    rw [h_rec, h_tel]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  unfold deltaMinus
  rw [h_num, add_div]
  congr 1
  · field_simp [hVz_pos.ne', hVz₀_pos.ne']
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      have hp_mem := (Finset.mem_sdiff.mp hp).1
      exact_mod_cast (Nat.mem_primesBelow.mp hp_mem).2.pos
    have hVp_pos := mertensProd_pos p
    unfold deltaPlus
    field_simp [hVz_pos.ne', hp_pos.ne', hVp_pos.ne']

/-! ### Lemma 2: Universal Mertens Ratio & One-Direction Abel Upper Bound -/

private lemma neg_log_one_sub_sub_le_sq {x : ℝ} (hx0 : 0 ≤ x) (hx_half : x ≤ 1 / 2) :
    0 ≤ -Real.log (1 - x) - x ∧ -Real.log (1 - x) - x ≤ x ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - t
  have hg_deriv : ∀ t ∈ Set.Icc 0 x, HasDerivAt g (t / (1 - t)) t := by
    intro t ht
    have ht1 : 0 < 1 - t := by linarith [ht.2, hx_half]
    have hd1 : HasDerivAt (fun y ↦ 1 - y) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hd2 : HasDerivAt (fun y ↦ -Real.log (1 - y)) (-((-1) / (1 - t))) t :=
      ((Real.hasDerivAt_log ht1.ne').comp t hd1).fun_neg.congr_deriv (by ring)
    refine (hd2.fun_sub (hasDerivAt_id t)).congr_deriv ?_
    field_simp [ht1.ne']
    ring
  have hg_cont : ContinuousOn g (Set.Icc 0 x) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn (fun t : ℝ ↦ t / (1 - t)) (Set.Icc 0 x) :=
    continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun t ht ↦
      ne_of_gt (by linarith [ht.2, hx_half] : (0 : ℝ) < 1 - t)
  have h_ftc : ∫ t in (0 : ℝ)..x, t / (1 - t) = g x - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hg_deriv t (Set.uIcc_of_le hx0 ▸ ht))
      (hg'_cont.intervalIntegrable_of_Icc hx0)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at h_ftc
  have h_nn : 0 ≤ ∫ t in (0 : ℝ)..x, t / (1 - t) :=
    intervalIntegral.integral_nonneg hx0 fun t ht ↦
      div_nonneg ht.1 (by linarith [ht.2, hx_half])
  have h_int_ub : ∫ t in (0 : ℝ)..x, t / (1 - t) ≤ x ^ 2 := by
    have h2x : ∫ t in (0 : ℝ)..x, (2 * t) = x ^ 2 := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t :=
        fun t _ ↦ (hasDerivAt_pow 2 t).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul continuous_id).continuousOn.intervalIntegrable_of_Icc hx0)]
      ring
    rw [← h2x]
    refine intervalIntegral.integral_mono_on hx0 (hg'_cont.intervalIntegrable_of_Icc hx0)
      ((continuous_const.mul continuous_id).continuousOn.intervalIntegrable_of_Icc hx0)
      fun t ht ↦ ?_
    have ht1 : 1 / 2 ≤ 1 - t := by linarith [ht.2, hx_half]
    calc t / (1 - t) ≤ t / (1 / 2) := div_le_div_of_nonneg_left ht.1 (by norm_num) ht1
      _ = 2 * t := by ring
  dsimp [g] at h_ftc
  exact ⟨h_ftc ▸ h_nn, h_ftc ▸ h_int_ub⟩

private lemma exists_mertensRatio_const :
    ∃ C₃ : ℝ, 1 ≤ C₃ ∧ ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
          mertensProd w / mertensProd z ∧
        mertensProd w / mertensProd z ≤
          (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_abs_sum_prime_inv_sdiff_sub_log_log_le
  set B₀ : ℝ := C₂ + 2
  have hB₀_pos : 0 < B₀ := by linarith
  set C₃ : ℝ := max 1 (max (2 * B₀) (2 * B₀ * Real.exp (B₀ / Real.log 2)))
  have hC₃_ge1 : 1 ≤ C₃ := le_max_left _ _
  have hC₃_ge_2B₀ : 2 * B₀ ≤ C₃ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₃_ge_exp : 2 * B₀ * Real.exp (B₀ / Real.log 2) ≤ C₃ :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C₃, hC₃_ge1, fun w z hw hwz ↦ ?_⟩
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hw2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hlogw_pos : 0 < Real.log (w : ℝ) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_le_w : Real.log (2 : ℝ) ≤ Real.log (w : ℝ) := Real.log_le_log (by norm_num) hw2
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hratio_pos : 0 < mertensProd w / mertensProd z :=
    div_pos (mertensProd_pos w) (mertensProd_pos z)
  have h_prod_ratio :
      mertensProd w / mertensProd z =
        (∏ p ∈ z.primesBelow \ w.primesBelow, (1 - 1 / (p : ℝ)))⁻¹ := by
    have hsub : w.primesBelow ⊆ z.primesBelow := Nat.primesBelow_mono hwz
    unfold mertensProd
    rw [← Finset.prod_sdiff hsub]
    have hp1 : 0 < ∏ x ∈ w.primesBelow, (1 - 1 / (x : ℝ)) := by
      refine Finset.prod_pos fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hp2 : 0 < ∏ x ∈ z.primesBelow \ w.primesBelow, (1 - 1 / (x : ℝ)) := by
      refine Finset.prod_pos fun p hp ↦ ?_
      have hp2' : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesBelow.mp (Finset.sdiff_subset hp)).2.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2'
      linarith
    field_simp [hp1.ne', hp2.ne']
  have h_log_ratio :
      Real.log (mertensProd w / mertensProd z) =
        ∑ p ∈ z.primesBelow \ w.primesBelow, (-Real.log (1 - 1 / (p : ℝ))) := by
    rw [h_prod_ratio, Real.log_inv, Real.log_prod, ← Finset.sum_neg_distrib]
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.mem_primesBelow.mp (Finset.sdiff_subset hp)).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have h_sq_sum :
      0 ≤ ∑ p ∈ z.primesBelow \ w.primesBelow, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)) ∧
        ∑ p ∈ z.primesBelow \ w.primesBelow, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)) ≤
          2 / Real.log (w : ℝ) := by
    have h_term : ∀ p ∈ z.primesBelow \ w.primesBelow,
        0 ≤ -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) ∧
          -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) ≤ (1 / (p : ℝ)) ^ 2 := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesBelow.mp (Finset.sdiff_subset hp)).2.two_le
      exact neg_log_one_sub_sub_le_sq (by positivity)
        (one_div_le_one_div_of_le (by norm_num) hp2)
    refine ⟨Finset.sum_nonneg fun p hp ↦ (h_term p hp).1, ?_⟩
    calc ∑ p ∈ z.primesBelow \ w.primesBelow, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))
        ≤ ∑ p ∈ z.primesBelow \ w.primesBelow, 1 / (p : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          exact (h_term p hp).2.trans_eq (by ring)
      _ ≤ ∑ k ∈ Finset.Ico w z, 1 / (k : ℝ) ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun _ _ _ ↦ by positivity)
          simp only [Finset.mem_sdiff, Nat.mem_primesBelow, Finset.mem_Ico] at hp ⊢
          refine ⟨?_, hp.1.1⟩
          by_contra hlt; exact hp.2 ⟨not_le.mp hlt, hp.1.2⟩
      _ ≤ ∑ k ∈ Finset.Ico w z, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk
          have hk2 : 2 ≤ k := by omega
          have hk2_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
            field_simp [hk_pos.ne', show (k : ℝ) - 1 ≠ 0 by linarith]
            ring
          rw [hdiff]
          refine div_le_div_of_nonneg_left (by norm_num)
            (mul_pos (by linarith) hk_pos) ?_
          nlinarith [hk2_real, hk_pos.le]
      _ = 1 / ((w - 1 : ℕ) : ℝ) - 1 / ((z - 1 : ℕ) : ℝ) := by
          have h_shift :
              ∑ k ∈ Finset.Ico w z, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
                ∑ j ∈ Finset.Ico (w - 1) (z - 1), (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_bij (fun k _ ↦ k - 1)
              (fun k hk ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hk; omega))
              (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
              (fun j hj ↦ ⟨j + 1, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega), by omega⟩)
              (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Nat.sub_add_cancel (by omega)])
          rw [h_shift]
          have htel : ∀ d : ℕ,
              ∑ j ∈ Finset.Ico (w - 1) ((w - 1) + d), (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) =
                1 / ((w - 1 : ℕ) : ℝ) - 1 / (((w - 1) + d : ℕ) : ℝ) := by
            intro d
            induction d with
            | zero => simp
            | succ d ih =>
              rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
              ring
          have hzw : (w - 1) + (z - w) = z - 1 := by omega
          simpa [hzw] using htel (z - w)
      _ ≤ 2 / Real.log (w : ℝ) := by
          have hw1_pos : (0 : ℝ) < ((w - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < w - 1)
          have hz1_nn : (0 : ℝ) ≤ 1 / ((z - 1 : ℕ) : ℝ) := by positivity
          have h_half : (w : ℝ) ≤ 2 * ((w - 1 : ℕ) : ℝ) := by
            have : w ≤ 2 * (w - 1) := by omega
            exact_mod_cast this
          have h_logw_le : Real.log (w : ℝ) ≤ (w : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos hw_pos]
          have h1 : 1 / ((w - 1 : ℕ) : ℝ) ≤ 2 / (w : ℝ) := by
            rw [div_le_div_iff₀ hw1_pos hw_pos]; linarith
          have h2 : 2 / (w : ℝ) ≤ 2 / Real.log (w : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) hlogw_pos h_logw_le
          linarith
  have h_abs_log :
      |Real.log (mertensProd w / mertensProd z) - Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))| ≤
        B₀ / Real.log (w : ℝ) := by
    have h_split :
        Real.log (mertensProd w / mertensProd z) - Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)) =
          ((∑ p ∈ z.primesBelow \ w.primesBelow, 1 / (p : ℝ)) -
            Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))) +
          ∑ p ∈ z.primesBelow \ w.primesBelow, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)) := by
      rw [h_log_ratio]
      simp only [Finset.sum_sub_distrib]
      ring
    rw [h_split]
    have h1 := hC₂ w z hw hwz
    have h2 : |∑ p ∈ z.primesBelow \ w.primesBelow, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))| ≤
        2 / Real.log (w : ℝ) := by
      rw [abs_of_nonneg h_sq_sum.1]; exact h_sq_sum.2
    have hadd := abs_add_le
      ((∑ p ∈ z.primesBelow \ w.primesBelow, 1 / (p : ℝ)) -
        Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)))
      (∑ p ∈ z.primesBelow \ w.primesBelow, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)))
    have hB_div : B₀ / Real.log (w : ℝ) = C₂ / Real.log (w : ℝ) + 2 / Real.log (w : ℝ) := by
      dsimp [B₀]; ring
    linarith
  set x : ℝ :=
    Real.log (mertensProd w / mertensProd z) - Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))
  have hx_eq : mertensProd w / mertensProd z =
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * Real.exp x := by
    dsimp [x]
    rw [Real.exp_sub, Real.exp_log hratio_pos, Real.exp_log (div_pos hlogz_pos hlogw_pos)]
    field_simp [hlogz_pos.ne', hlogw_pos.ne']
  have hzw_pos : 0 < Real.log (z : ℝ) / Real.log (w : ℝ) := div_pos hlogz_pos hlogw_pos
  rw [hx_eq]
  by_cases hbig : 2 * B₀ ≤ Real.log (w : ℝ)
  · have hx_half : |x| ≤ 1 / 2 := by
      calc |x| ≤ B₀ / Real.log (w : ℝ) := h_abs_log
        _ ≤ B₀ / (2 * B₀) := div_le_div_of_nonneg_left hB₀_pos.le (by positivity) hbig
        _ = 1 / 2 := by field_simp [hB₀_pos.ne']
    have hx_le : x ≤ 1 / 2 := (abs_le.mp hx_half).2
    have hx_ge : -(1 / 2 : ℝ) ≤ x := (abs_le.mp hx_half).1
    have h_low_exp : 1 - C₃ / Real.log (w : ℝ) ≤ Real.exp x := by
      have h1 : 1 - B₀ / Real.log (w : ℝ) ≤ 1 + x := by
        linarith [(abs_le.mp h_abs_log).1]
      have h2 : B₀ / Real.log (w : ℝ) ≤ C₃ / Real.log (w : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hlogw_pos.le
      linarith [Real.add_one_le_exp x]
    have h_up_exp : Real.exp x ≤ 1 + C₃ / Real.log (w : ℝ) := by
      have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have h1x_pos : 0 < 1 - x := by linarith
      have hexp_le : Real.exp x ≤ (1 - x)⁻¹ := by
        rw [← inv_inv (Real.exp x), ← Real.exp_neg]
        exact inv_anti₀ h1x_pos h1
      have hinv_le : (1 - x)⁻¹ ≤ 1 + 2 * B₀ / Real.log (w : ℝ) := by
        have hx_bnd : x ≤ B₀ / Real.log (w : ℝ) := (abs_le.mp h_abs_log).2
        have h2B : 2 * B₀ / Real.log (w : ℝ) = 2 * (B₀ / Real.log (w : ℝ)) := by ring
        rw [h2B, inv_le_iff_one_le_mul₀' h1x_pos]
        nlinarith [div_nonneg hB₀_pos.le hlogw_pos.le, hx_le, hx_bnd]
      have h2B_le : 2 * B₀ / Real.log (w : ℝ) ≤ C₃ / Real.log (w : ℝ) :=
        div_le_div_of_nonneg_right hC₃_ge_2B₀ hlogw_pos.le
      linarith
    exact ⟨mul_le_mul_of_nonneg_left h_low_exp hzw_pos.le,
      mul_le_mul_of_nonneg_left h_up_exp hzw_pos.le⟩
  · have hlt : Real.log (w : ℝ) < 2 * B₀ := lt_of_not_ge hbig
    have h_low_exp : 1 - C₃ / Real.log (w : ℝ) ≤ Real.exp x := by
      have h1 : 2 * B₀ / Real.log (w : ℝ) ≤ C₃ / Real.log (w : ℝ) :=
        div_le_div_of_nonneg_right hC₃_ge_2B₀ hlogw_pos.le
      have h2 : 1 < 2 * B₀ / Real.log (w : ℝ) := (one_lt_div hlogw_pos).mpr hlt
      linarith [(Real.exp_pos x).le]
    have h_up_exp : Real.exp x ≤ 1 + C₃ / Real.log (w : ℝ) := by
      have hx_ub : x ≤ B₀ / Real.log (w : ℝ) := (abs_le.mp h_abs_log).2
      have hB_div : B₀ / Real.log (w : ℝ) ≤ B₀ / Real.log (2 : ℝ) :=
        div_le_div_of_nonneg_left hB₀_pos.le hlog2_pos hlog2_le_w
      have hexp_le : Real.exp x ≤ Real.exp (B₀ / Real.log 2) :=
        Real.exp_le_exp.mpr (hx_ub.trans hB_div)
      have h_mul : Real.exp (B₀ / Real.log 2) ≤ (2 * B₀ / Real.log (w : ℝ)) * Real.exp (B₀ / Real.log 2) := by
        have h1 : 1 ≤ 2 * B₀ / Real.log (w : ℝ) := (one_le_div hlogw_pos).mpr hlt.le
        calc Real.exp (B₀ / Real.log 2) = 1 * Real.exp (B₀ / Real.log 2) := (one_mul _).symm
          _ ≤ (2 * B₀ / Real.log (w : ℝ)) * Real.exp (B₀ / Real.log 2) := by gcongr
      have h_le_C₃ : (2 * B₀ / Real.log (w : ℝ)) * Real.exp (B₀ / Real.log 2) ≤ C₃ / Real.log (w : ℝ) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hC₃_ge_exp hlogw_pos.le
      linarith
    exact ⟨mul_le_mul_of_nonneg_left h_low_exp hzw_pos.le,
      mul_le_mul_of_nonneg_left h_up_exp hzw_pos.le⟩

private lemma discrete_abel_forward {a b : ℕ} (hab : a < b) (A h : ℕ → ℝ) (hAz : A b = 0) :
    ∑ k ∈ Finset.Ico a b, (A k - A (k + 1)) * h k =
      A a * h a + ∑ k ∈ Finset.Ico a (b - 1), A (k + 1) * (h (k + 1) - h k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  clear hab
  induction d generalizing a with
  | zero =>
    simp only [Nat.add_zero, add_tsub_cancel_right]
    have hIco : Finset.Ico a (a + 1) = {a} := Nat.Ico_succ_singleton a
    have hemp : Finset.Ico a a = ∅ := Finset.Ico_self a
    rw [hIco, hemp, Finset.sum_singleton, Finset.sum_empty, hAz]
    ring
  | succ d ih =>
    have h_eq : a + (d + 1) + 1 - 1 = a + (d + 1) := by omega
    rw [h_eq]
    have h1 : Finset.Ico a (a + (d + 1) + 1) = insert a (Finset.Ico (a + 1) (a + (d + 1) + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h2 : Finset.Ico a (a + (d + 1)) = insert a (Finset.Ico (a + 1) (a + (d + 1))) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have h_ih := ih (a := a + 1) (by
      rw [show a + 1 + d + 1 = a + (d + 1) + 1 by omega]; exact hAz)
    have heq1 : a + 1 + d + 1 = a + (d + 1) + 1 := by omega
    rw [heq1, h_eq] at h_ih
    rw [h_ih]
    ring

private lemma discrete_abel_backward {a b : ℕ} (hab : a < b) (U h : ℕ → ℝ) :
    U a * h a + ∑ k ∈ Finset.Ico a (b - 1), U (k + 1) * (h (k + 1) - h k) =
      U b * h (b - 1) + ∑ k ∈ Finset.Ico a b, (U k - U (k + 1)) * h k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  clear hab
  induction d generalizing a with
  | zero =>
    simp only [Nat.add_zero, add_tsub_cancel_right]
    have hIco : Finset.Ico a (a + 1) = {a} := Nat.Ico_succ_singleton a
    have hemp : Finset.Ico a a = ∅ := Finset.Ico_self a
    rw [hIco, hemp, Finset.sum_singleton, Finset.sum_empty]
    ring
  | succ d ih =>
    have h_eq : a + (d + 1) + 1 - 1 = a + (d + 1) := by omega
    rw [h_eq]
    have h1 : Finset.Ico a (a + (d + 1)) = insert a (Finset.Ico (a + 1) (a + (d + 1))) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h2 : Finset.Ico a (a + (d + 1) + 1) = insert a (Finset.Ico (a + 1) (a + (d + 1) + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have h_ih := ih (a := a + 1)
    have heq1 : a + 1 + d + 1 = a + (d + 1) + 1 := by omega
    rw [heq1, h_eq] at h_ih
    linarith

private lemma abel_sdiff_antitone_upper
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_nn : 0 ≤ C₃)
    {z₀ z : ℕ} (hz₀ : 2 ≤ z₀) (hz : z₀ ≤ z) {D : ℝ} (hD : 1 < D)
    {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc (Real.log D / Real.log (z : ℝ)) (Real.log D / Real.log (z₀ : ℝ))))
    (hg_anti : AntitoneOn g (Set.Icc (Real.log D / Real.log (z : ℝ)) (Real.log D / Real.log (z₀ : ℝ))))
    (hg_nn : ∀ t ∈ Set.Icc (Real.log D / Real.log (z : ℝ)) (Real.log D / Real.log (z₀ : ℝ)), 0 ≤ g t) :
    ∑ p ∈ z.primesBelow \ z₀.primesBelow,
        (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) ≤
      (1 / (Real.log D / Real.log (z : ℝ))) *
          (∫ t in (Real.log D / Real.log (z : ℝ))..(Real.log D / Real.log (z₀ : ℝ)), g t) +
        (C₃ / Real.log (z : ℝ)) * g (Real.log D / Real.log (z : ℝ)) +
        (2 * C₃ / ((Real.log D / Real.log (z : ℝ)) * Real.log D)) *
          (∫ t in (Real.log D / Real.log (z : ℝ))..(Real.log D / Real.log (z₀ : ℝ)), t * g t) := by
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  set s : ℝ := Real.log D / Real.log (z : ℝ)
  set s₀ : ℝ := Real.log D / Real.log (z₀ : ℝ)
  have hs_pos : 0 < s := div_pos hlogD_pos hlogz_pos
  have hs_le_s₀ : s ≤ s₀ :=
    div_le_div_of_nonneg_left hlogD_pos.le hlogz₀_pos (Real.log_le_log hz₀_pos (by exact_mod_cast hz))
  have hs_mem : s ∈ Set.Icc s s₀ := ⟨le_rfl, hs_le_s₀⟩
  rcases eq_or_lt_of_le hz with rfl | hz_lt
  · simp only [s, s₀, Finset.sdiff_self, Finset.sum_empty, intervalIntegral.integral_same,
      mul_zero, zero_add, add_zero]
    exact mul_nonneg (div_nonneg hC₃_nn hlogz_pos.le) (hg_nn s hs_mem)
  have hs_lt_s₀ : s < s₀ :=
    div_lt_div_of_pos_left hlogD_pos hlogz₀_pos (Real.log_lt_log hz₀_pos (by exact_mod_cast hz_lt))
  have hz₀z_real : (z₀ : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  let h : ℝ → ℝ := fun x ↦ g (Real.log D / Real.log x)
  have h_mem : ∀ x ∈ Set.Icc (z₀ : ℝ) (z : ℝ), Real.log D / Real.log x ∈ Set.Icc s s₀ := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hz₀_pos hx.1
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlogz₀_pos (Real.log_le_log hz₀_pos hx.1)
    exact ⟨div_le_div_of_nonneg_left hlogD_pos.le hlogx_pos (Real.log_le_log hx_pos hx.2),
      div_le_div_of_nonneg_left hlogD_pos.le hlogz₀_pos (Real.log_le_log hz₀_pos hx.1)⟩
  have h_mono : MonotoneOn h (Set.Icc (z₀ : ℝ) (z : ℝ)) := by
    intro x₁ hx₁ x₂ hx₂ hx12
    have hlog1 : 0 < Real.log x₁ := lt_of_lt_of_le hlogz₀_pos (Real.log_le_log hz₀_pos hx₁.1)
    have hlog_le : Real.log x₁ ≤ Real.log x₂ :=
      Real.log_le_log (lt_of_lt_of_le hz₀_pos hx₁.1) hx12
    exact hg_anti (h_mem x₂ hx₂) (h_mem x₁ hx₁)
      (div_le_div_of_nonneg_left hlogD_pos.le hlog1 hlog_le)
  have h_nn : ∀ x ∈ Set.Icc (z₀ : ℝ) (z : ℝ), 0 ≤ h x :=
    fun x hx ↦ hg_nn _ (h_mem x hx)
  have h_cont : ContinuousOn h (Set.Icc (z₀ : ℝ) (z : ℝ)) := by
    refine hg_cont.comp ?_ fun x hx ↦ h_mem x hx
    exact continuousOn_const.div
      (Real.continuousOn_log.mono fun x hx ↦ (lt_of_lt_of_le hz₀_pos hx.1).ne')
      fun x hx ↦ (lt_of_lt_of_le hlogz₀_pos (Real.log_le_log hz₀_pos hx.1)).ne'
  let A : ℕ → ℝ := fun k ↦ mertensProd k / mertensProd z - 1
  have hAz : A z = 0 := by simp [A, (mertensProd_pos z).ne']
  have hA_diff : ∀ k ∈ Finset.Ico z₀ z,
      A k - A (k + 1) = if k.Prime then mertensProd k / ((k : ℝ) * mertensProd z) else 0 := by
    intro k hk
    have hk_lt : k < z := (Finset.mem_Ico.mp hk).2
    have hVz_pos := mertensProd_pos z
    have h_m_succ : mertensProd (k + 1) =
        mertensProd k - (if k.Prime then (1 / (k : ℝ)) * mertensProd k else 0) := by
      have htel := mertensProd_telescoping (Nat.le_succ k)
      rw [primesBelow_succ_eq] at htel
      split_ifs with hkp
      · simp only [hkp, ↓reduceIte] at htel
        have hk_not : k ∉ k.primesBelow := by simp [Nat.mem_primesBelow]
        have hsdiff : insert k k.primesBelow \ k.primesBelow = {k} := by
          ext q; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hq, hnq⟩; exact rfl; exact absurd hq hnq
          · rintro rfl; exact ⟨Or.inl rfl, hk_not⟩
        rw [hsdiff, Finset.sum_singleton] at htel
        exact htel
      · simp only [hkp, ↓reduceIte, Finset.sdiff_self, Finset.sum_empty] at htel
        exact htel
    dsimp [A]
    rw [h_m_succ]
    split_ifs
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by
        rw [Finset.mem_Ico] at hk; exact_mod_cast (by omega : 0 < k)
      field_simp [hVz_pos.ne', hk_pos.ne']
      ring
    · ring
  have h_sum_eq :
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) =
        ∑ k ∈ Finset.Ico z₀ z, (A k - A (k + 1)) * h (k : ℝ) := by
    have h_set : z.primesBelow \ z₀.primesBelow = (Finset.Ico z₀ z).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ico, Nat.mem_primesBelow]
      constructor
      · rintro ⟨⟨hpz, hpp⟩, hnp⟩
        refine ⟨⟨?_, hpz⟩, hpp⟩
        by_contra hlt; exact hnp ⟨not_le.mp hlt, hpp⟩
      · rintro ⟨⟨hzp, hpz⟩, hpp⟩
        exact ⟨⟨hpz, hpp⟩, fun h ↦ absurd h.1 (not_lt.mpr hzp)⟩
    rw [h_set, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hA_diff k hk]
    split_ifs <;> simp [h]
  rw [h_sum_eq]
  have h_abel_fwd := discrete_abel_forward hz_lt A (fun k ↦ h (k : ℝ)) hAz
  rw [h_abel_fwd]
  let U₀ : ℝ → ℝ := fun x ↦
    (Real.log (z : ℝ) / Real.log x - 1) + C₃ * Real.log (z : ℝ) / (Real.log x) ^ 2
  have hA_le_U₀ : ∀ k : ℕ, z₀ ≤ k → k ≤ z → A k ≤ U₀ (k : ℝ) := by
    intro k hzk hkz
    have hk2 : 2 ≤ k := by omega
    have h_ratio := hC₃ k z hk2 hkz
    dsimp [A, U₀]
    have h_mul : (Real.log (z : ℝ) / Real.log (k : ℝ)) * (1 + C₃ / Real.log (k : ℝ)) - 1 =
        (Real.log (z : ℝ) / Real.log (k : ℝ) - 1) +
          C₃ * Real.log (z : ℝ) / (Real.log (k : ℝ)) ^ 2 := by
      ring
    linarith
  have h_bound_U₀ :
      A z₀ * h (z₀ : ℝ) + ∑ k ∈ Finset.Ico z₀ (z - 1), A (k + 1) * (h ((k + 1 : ℕ) : ℝ) - h (k : ℝ)) ≤
        U₀ (z₀ : ℝ) * h (z₀ : ℝ) +
          ∑ k ∈ Finset.Ico z₀ (z - 1), U₀ ((k + 1 : ℕ) : ℝ) * (h ((k + 1 : ℕ) : ℝ) - h (k : ℝ)) := by
    refine add_le_add ?_ (Finset.sum_le_sum fun k hk ↦ ?_)
    · exact mul_le_mul_of_nonneg_right (hA_le_U₀ z₀ le_rfl hz)
        (h_nn _ ⟨le_rfl, hz₀z_real⟩)
    · rw [Finset.mem_Ico] at hk
      have hk_mem : (k : ℝ) ∈ Set.Icc (z₀ : ℝ) (z : ℝ) :=
        ⟨by exact_mod_cast hk.1, by exact_mod_cast (by omega : k ≤ z)⟩
      have hk1_mem : ((k + 1 : ℕ) : ℝ) ∈ Set.Icc (z₀ : ℝ) (z : ℝ) :=
        ⟨by exact_mod_cast (by omega : z₀ ≤ k + 1), by exact_mod_cast (by omega : k + 1 ≤ z)⟩
      have h_diff_nn : 0 ≤ h ((k + 1 : ℕ) : ℝ) - h (k : ℝ) :=
        sub_nonneg.mpr (h_mono hk_mem hk1_mem (by exact_mod_cast Nat.le_succ k))
      exact mul_le_mul_of_nonneg_right (hA_le_U₀ (k + 1) (by omega) (by omega)) h_diff_nn
  have h_abel_bwd := discrete_abel_backward hz_lt (fun k ↦ U₀ (k : ℝ)) (fun k ↦ h (k : ℝ))
  have h_term1 : U₀ (z : ℝ) * h ((z - 1 : ℕ) : ℝ) ≤ (C₃ / Real.log (z : ℝ)) * g s := by
    have hUz : U₀ (z : ℝ) = C₃ / Real.log (z : ℝ) := by
      dsimp [U₀]
      field_simp [hlogz_pos.ne']
      ring
    have hz1_mem : ((z - 1 : ℕ) : ℝ) ∈ Set.Icc (z₀ : ℝ) (z : ℝ) :=
      ⟨by exact_mod_cast (by omega : z₀ ≤ z - 1), by exact_mod_cast Nat.sub_le z 1⟩
    have hz_mem : (z : ℝ) ∈ Set.Icc (z₀ : ℝ) (z : ℝ) := ⟨hz₀z_real, le_rfl⟩
    have hh_le : h ((z - 1 : ℕ) : ℝ) ≤ h (z : ℝ) :=
      h_mono hz1_mem hz_mem (by exact_mod_cast Nat.sub_le z 1)
    rw [hUz]
    exact mul_le_mul_of_nonneg_left hh_le (div_nonneg hC₃_nn hlogz_pos.le)
  let U₀' : ℝ → ℝ := fun x ↦
    -(Real.log (z : ℝ) / (x * (Real.log x) ^ 2) +
      2 * C₃ * Real.log (z : ℝ) / (x * (Real.log x) ^ 3))
  have hU₀_deriv : ∀ x ∈ Set.Icc (z₀ : ℝ) (z : ℝ), HasDerivAt U₀ (U₀' x) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hz₀_pos hx.1
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlogz₀_pos (Real.log_le_log hz₀_pos hx.1)
    have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (z : ℝ) / Real.log y - 1)
        (-(Real.log (z : ℝ) / (x * (Real.log x) ^ 2))) x := by
      have hinv := (Real.hasDerivAt_log hx_pos.ne').inv hlogx_pos.ne'
      have hmul := (hinv.const_mul (Real.log (z : ℝ))).sub_const 1
      refine hmul.congr_deriv ?_
      field_simp [hx_pos.ne', hlogx_pos.ne']
    have hd2 : HasDerivAt (fun y : ℝ ↦ C₃ * Real.log (z : ℝ) / (Real.log y) ^ 2)
        (-(2 * C₃ * Real.log (z : ℝ) / (x * (Real.log x) ^ 3))) x := by
      have hpow := ((Real.hasDerivAt_log hx_pos.ne').pow 2).inv (pow_ne_zero 2 hlogx_pos.ne')
      have hmul := hpow.const_mul (C₃ * Real.log (z : ℝ))
      refine hmul.congr_deriv ?_
      simp only [Pi.pow_apply]
      field_simp [hx_pos.ne', hlogx_pos.ne']
      ring
    refine (hd1.add hd2).congr_deriv ?_
    dsimp [U₀']
    ring
  have hU₀'_cont : ContinuousOn U₀' (Set.Icc (z₀ : ℝ) (z : ℝ)) := by
    have hlog_cont : ContinuousOn Real.log (Set.Icc (z₀ : ℝ) (z : ℝ)) :=
      Real.continuousOn_log.mono fun x hx ↦ (lt_of_lt_of_le hz₀_pos hx.1).ne'
    have hd1 : ContinuousOn (fun x : ℝ ↦ Real.log (z : ℝ) / (x * (Real.log x) ^ 2))
        (Set.Icc (z₀ : ℝ) (z : ℝ)) :=
      continuousOn_const.div (continuousOn_id.mul (hlog_cont.pow 2)) fun x hx ↦
        mul_ne_zero (lt_of_lt_of_le hz₀_pos hx.1).ne'
          (pow_ne_zero 2 (lt_of_lt_of_le hlogz₀_pos (Real.log_le_log hz₀_pos hx.1)).ne')
    have hd2 : ContinuousOn (fun x : ℝ ↦ 2 * C₃ * Real.log (z : ℝ) / (x * (Real.log x) ^ 3))
        (Set.Icc (z₀ : ℝ) (z : ℝ)) :=
      continuousOn_const.div (continuousOn_id.mul (hlog_cont.pow 3)) fun x hx ↦
        mul_ne_zero (lt_of_lt_of_le hz₀_pos hx.1).ne'
          (pow_ne_zero 3 (lt_of_lt_of_le hlogz₀_pos (Real.log_le_log hz₀_pos hx.1)).ne')
    exact (hd1.add hd2).neg
  have h_term2_sum :
      ∑ k ∈ Finset.Ico z₀ z, (U₀ (k : ℝ) - U₀ ((k + 1 : ℕ) : ℝ)) * h (k : ℝ) ≤
        ∑ k ∈ Finset.Ico z₀ z, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (-U₀' x) * h x := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hk_sub : Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Set.Icc (z₀ : ℝ) (z : ℝ) :=
      fun x hx ↦ ⟨le_trans (by exact_mod_cast hk.1) hx.1,
        hx.2.trans (by exact_mod_cast hk.2)⟩
    have h_ftc : U₀ (k : ℝ) - U₀ ((k + 1 : ℕ) : ℝ) =
        ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (-U₀' x) := by
      have h0 : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), U₀' x = U₀ ((k + 1 : ℕ) : ℝ) - U₀ (k : ℝ) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x hx ↦ hU₀_deriv x (hk_sub (Set.uIcc_of_le hk_le ▸ hx)))
          ((hU₀'_cont.mono hk_sub).intervalIntegrable_of_Icc hk_le)
      rw [intervalIntegral.integral_neg, h0]
      ring
    rw [h_ftc, ← intervalIntegral.integral_mul_const]
    have h_int_l : IntervalIntegrable (fun x : ℝ ↦ (-U₀' x) * h (k : ℝ)) volume
        (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      ((hU₀'_cont.mono hk_sub).neg.mul_const (h (k : ℝ))).intervalIntegrable_of_Icc hk_le
    have h_int_r : IntervalIntegrable (fun x : ℝ ↦ (-U₀' x) * h x) volume
        (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      ((hU₀'_cont.mono hk_sub).neg.mul (h_cont.mono hk_sub)).intervalIntegrable_of_Icc hk_le
    refine intervalIntegral.integral_mono_on hk_le h_int_l h_int_r fun x hx ↦ ?_
    have hx_mem := hk_sub hx
    have hx_pos : 0 < x := lt_of_lt_of_le hz₀_pos hx_mem.1
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlogz₀_pos (Real.log_le_log hz₀_pos hx_mem.1)
    have h_U'_nn : 0 ≤ -U₀' x := by
      dsimp [U₀']; rw [neg_neg]
      exact add_nonneg (div_nonneg hlogz_pos.le (mul_nonneg hx_pos.le (sq_nonneg _)))
        (div_nonneg (by positivity) (mul_nonneg hx_pos.le (pow_nonneg hlogx_pos.le 3)))
    have hk_mem : (k : ℝ) ∈ Set.Icc (z₀ : ℝ) (z : ℝ) :=
      hk_sub ⟨le_rfl, hk_le⟩
    exact mul_le_mul_of_nonneg_left (h_mono hk_mem hx_mem hx.1) h_U'_nn
  have h_sum_adj :
      ∑ k ∈ Finset.Ico z₀ z, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (-U₀' x) * h x =
        ∫ x in (z₀ : ℝ)..(z : ℝ), (-U₀' x) * h x := by
    obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_lt hz_lt
    have h_ind : ∀ m : ℕ, m ≤ d + 1 →
        ∑ k ∈ Finset.Ico z₀ (z₀ + m), ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (-U₀' x) * h x =
          ∫ x in (z₀ : ℝ)..((z₀ + m : ℕ) : ℝ), (-U₀' x) * h x := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 : Finset.Ico z₀ (z₀ + (m + 1)) = insert (z₀ + m) (Finset.Ico z₀ (z₀ + m)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp), ih (by omega), add_comm]
        have hint1 : IntervalIntegrable (fun x : ℝ ↦ (-U₀' x) * h x) volume
            (z₀ : ℝ) ((z₀ + m : ℕ) : ℝ) := by
          have hsub : Set.Icc (z₀ : ℝ) ((z₀ + m : ℕ) : ℝ) ⊆ Set.Icc (z₀ : ℝ) (z : ℝ) :=
            fun x hx ↦ ⟨hx.1, hx.2.trans (by exact_mod_cast (by omega : z₀ + m ≤ z))⟩
          exact ((hU₀'_cont.mono hsub).neg.mul (h_cont.mono hsub)).intervalIntegrable_of_Icc
            (by exact_mod_cast (by omega : z₀ ≤ z₀ + m))
        have hint2 : IntervalIntegrable (fun x : ℝ ↦ (-U₀' x) * h x) volume
            ((z₀ + m : ℕ) : ℝ) ((z₀ + (m + 1) : ℕ) : ℝ) := by
          have hsub : Set.Icc ((z₀ + m : ℕ) : ℝ) ((z₀ + (m + 1) : ℕ) : ℝ) ⊆
              Set.Icc (z₀ : ℝ) (z : ℝ) :=
            fun x hx ↦ ⟨le_trans (by exact_mod_cast (by omega : z₀ ≤ z₀ + m)) hx.1,
              hx.2.trans (by exact_mod_cast (by omega : z₀ + (m + 1) ≤ z))⟩
          exact ((hU₀'_cont.mono hsub).neg.mul (h_cont.mono hsub)).intervalIntegrable_of_Icc
            (by exact_mod_cast (by omega : z₀ + m ≤ z₀ + (m + 1)))
        have h_add := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
        simpa [Nat.add_assoc] using h_add
    have hres := h_ind (d + 1) le_rfl
    have hd_eq' : z = z₀ + (d + 1) := by omega
    rwa [← hd_eq'] at hres
  have h_cov :
      ∫ x in (z₀ : ℝ)..(z : ℝ), (-U₀' x) * h x =
        (1 / s) * (∫ t in s..s₀, g t) +
          (2 * C₃ / (s * Real.log D)) * (∫ t in s..s₀, t * g t) := by
    let φ : ℝ → ℝ := fun x ↦ Real.log D / Real.log x
    let φ' : ℝ → ℝ := fun x ↦ -(Real.log D / (x * (Real.log x) ^ 2))
    let G : ℝ → ℝ := fun t ↦ (1 / s) * g t + (2 * C₃ / (s * Real.log D)) * (t * g t)
    have hφ_deriv : ∀ x ∈ Set.uIcc (z₀ : ℝ) (z : ℝ), HasDerivAt φ (φ' x) x := by
      intro x hx
      rw [Set.uIcc_of_le hz₀z_real] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hz₀_pos hx.1
      have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlogz₀_pos (Real.log_le_log hz₀_pos hx.1)
      have hd := ((Real.hasDerivAt_log hx_pos.ne').inv hlogx_pos.ne').const_mul (Real.log D)
      refine hd.congr_deriv ?_
      dsimp [φ']
      field_simp [hx_pos.ne', hlogx_pos.ne']
    have hφ'_cont : ContinuousOn φ' (Set.uIcc (z₀ : ℝ) (z : ℝ)) := by
      rw [Set.uIcc_of_le hz₀z_real]
      have hlog_cont : ContinuousOn Real.log (Set.Icc (z₀ : ℝ) (z : ℝ)) :=
        Real.continuousOn_log.mono fun x hx ↦ (lt_of_lt_of_le hz₀_pos hx.1).ne'
      exact (continuousOn_const.div (continuousOn_id.mul (hlog_cont.pow 2)) fun x hx ↦
        mul_ne_zero (lt_of_lt_of_le hz₀_pos hx.1).ne'
          (pow_ne_zero 2 (lt_of_lt_of_le hlogz₀_pos (Real.log_le_log hz₀_pos hx.1)).ne')).neg
    have hG_cont : ContinuousOn G (φ '' Set.uIcc (z₀ : ℝ) (z : ℝ)) := by
      have h_sub : φ '' Set.uIcc (z₀ : ℝ) (z : ℝ) ⊆ Set.Icc s s₀ := by
        rintro t ⟨x, hx, rfl⟩
        rw [Set.uIcc_of_le hz₀z_real] at hx
        exact h_mem x hx
      have hG_on : ContinuousOn G (Set.Icc s s₀) :=
        (continuousOn_const.mul hg_cont).add
          (continuousOn_const.mul (continuousOn_id.mul hg_cont))
      exact hG_on.mono h_sub
    have h_sub := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hG_cont
    have h_eq_integrand :
        ∫ x in (z₀ : ℝ)..(z : ℝ), (-U₀' x) * h x =
          - ∫ x in (z₀ : ℝ)..(z : ℝ), G (φ x) * φ' x := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hz₀z_real] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hz₀_pos hx.1
      have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlogz₀_pos (Real.log_le_log hz₀_pos hx.1)
      dsimp [G, φ, φ', U₀', h, s]
      field_simp [hlogD_pos.ne', hlogz_pos.ne', hlogx_pos.ne', hx_pos.ne']
    have hg_int : IntervalIntegrable g volume s s₀ := hg_cont.intervalIntegrable_of_Icc hs_le_s₀
    have htg_int : IntervalIntegrable (fun t : ℝ ↦ t * g t) volume s s₀ :=
      (continuousOn_id.mul hg_cont).intervalIntegrable_of_Icc hs_le_s₀
    simp only [Function.comp_apply] at h_sub
    rw [h_eq_integrand, h_sub, intervalIntegral.integral_symm]
    dsimp [G]
    rw [intervalIntegral.integral_add (hg_int.const_mul _) (htg_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  linarith [h_bound_U₀, h_abel_bwd, h_term1, h_term2_sum, h_sum_adj, h_cov]

/-! ### Lemma 4: Contracting Eigenfunction `(u⁺, u⁻)` with `ρ = 91 / 100` -/

private noncomputable def uPlus (s : ℝ) : ℝ :=
  if s < 3 then (3 / s) * Real.exp (-3) else Real.exp (-s)

private noncomputable def uMinus (s : ℝ) : ℝ :=
  Real.exp (-s)

private lemma uPlus_pos {s : ℝ} (hs : 0 < s) : 0 < uPlus s := by
  unfold uPlus
  split_ifs
  · exact mul_pos (div_pos (by norm_num) hs) (Real.exp_pos _)
  · exact Real.exp_pos _

private lemma uMinus_pos (s : ℝ) : 0 < uMinus s := Real.exp_pos _

private lemma uPlus_anti : AntitoneOn uPlus (Set.Ici (1 : ℝ)) := by
  intro a ha b hb hab
  have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hb_pos : 0 < b := lt_of_lt_of_le (by norm_num) hb
  unfold uPlus
  by_cases ha3 : a < 3 <;> by_cases hb3 : b < 3
  · simp only [ha3, hb3, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) ha_pos hab) (Real.exp_pos _).le
  · simp only [ha3, hb3, ↓reduceIte]
    have h1 : Real.exp (-b) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith [not_lt.mp hb3])
    have h2 : Real.exp (-3) ≤ (3 / a) * Real.exp (-3) := by
      have h3a : 1 ≤ 3 / a := (one_le_div ha_pos).mpr ha3.le
      calc Real.exp (-3) = 1 * Real.exp (-3) := (one_mul _).symm
        _ ≤ (3 / a) * Real.exp (-3) := by gcongr
    exact h1.trans h2
  · linarith [not_lt.mp ha3]
  · simp only [ha3, hb3, ↓reduceIte]
    exact Real.exp_le_exp.mpr (neg_le_neg hab)

private lemma uPlus_cont : ContinuousOn uPlus (Set.Ici (1 : ℝ)) := by
  have h_eq : Set.EqOn uPlus
      (fun s : ℝ ↦ if s ∈ Set.Iio (3 : ℝ) then (3 / s) * Real.exp (-3) else Real.exp (-s))
      (Set.Ici (1 : ℝ)) := by
    intro s _
    simp [uPlus]
  refine ContinuousOn.congr ?_ h_eq
  have hdiv : ContinuousOn (fun s : ℝ ↦ 3 / s) (Set.Ici (1 : ℝ) ∩ closure (Set.Iio (3 : ℝ))) :=
    continuousOn_const.div continuousOn_id fun s hs ↦ ne_of_gt (lt_of_lt_of_le (by norm_num) hs.1)
  refine ContinuousOn.if ?_ (hdiv.mul continuousOn_const) ?_
  · intro s hs
    have hs_fr : s ∈ frontier (Set.Iio (3 : ℝ)) := hs.2
    rw [frontier_Iio] at hs_fr
    subst hs_fr
    norm_num
  · exact (Real.continuous_exp.comp continuous_neg).continuousOn

private lemma uMinus_anti : Antitone uMinus := fun _ _ h ↦ Real.exp_le_exp.mpr (neg_le_neg h)

private lemma uMinus_cont : Continuous uMinus := Real.continuous_exp.comp continuous_neg

private lemma uPlus_le_three_exp_neg_three {s : ℝ} (hs : 1 ≤ s) :
    uPlus s ≤ 3 * Real.exp (-3) := by
  unfold uPlus
  split_ifs with h3
  · have h1 : 3 / s ≤ 3 := div_le_self (by norm_num) hs
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  · have h3s : 3 ≤ s := not_lt.mp h3
    calc Real.exp (-s) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 3 * Real.exp (-3) := by linarith [(Real.exp_pos (-3 : ℝ)).le]

private lemma uMinus_le_three_exp_neg_three {s : ℝ} (hs : 2 ≤ s) :
    uMinus s ≤ 3 * Real.exp (-3) := by
  unfold uMinus
  have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp (-s) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 1 * Real.exp (-3) := by rw [← Real.exp_add]; norm_num
    _ ≤ 3 * Real.exp (-3) := by gcongr

private lemma uMinus_contract {s b : ℝ} (hs : 3 ≤ s) (_hsb : s ≤ b) :
    (1 / s) * ∫ t in s..b, uMinus (t - 1) ≤ (91 / 100 : ℝ) * uPlus s := by
  have hs_pos : 0 < s := by linarith
  have h_uplus : uPlus s = Real.exp (-s) := by
    unfold uPlus; simp only [not_lt.mpr hs, ↓reduceIte]
  have h_int : ∫ t in s..b, uMinus (t - 1) = Real.exp (-(s - 1)) - Real.exp (-(b - 1)) := by
    have hd : ∀ t ∈ Set.uIcc s b, HasDerivAt (fun x : ℝ ↦ -Real.exp (-(x - 1))) (uMinus (t - 1)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ -(x - 1)) (-1) t := by
        simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).fun_neg
      refine (h1.exp.fun_neg).congr_deriv ?_
      simp [uMinus]
    have hcont : Continuous (fun t : ℝ ↦ uMinus (t - 1)) :=
      uMinus_cont.comp (continuous_id.sub continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    ring
  have h_int_le : ∫ t in s..b, uMinus (t - 1) ≤ Real.exp 1 * Real.exp (-s) := by
    rw [h_int]
    have h1 : Real.exp (-(s - 1)) = Real.exp 1 * Real.exp (-s) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [Real.exp_pos (-(b - 1))]
  have he1 : Real.exp 1 / 3 ≤ (91 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
  rw [h_uplus]
  calc (1 / s) * ∫ t in s..b, uMinus (t - 1)
      ≤ (1 / s) * (Real.exp 1 * Real.exp (-s)) := by gcongr
    _ ≤ (1 / 3) * (Real.exp 1 * Real.exp (-s)) := by gcongr
    _ = (Real.exp 1 / 3) * Real.exp (-s) := by ring
    _ ≤ (91 / 100 : ℝ) * Real.exp (-s) := by gcongr

private lemma exp_sub_three_div_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    Real.exp (x - 3) / x ≤ Real.exp (y - 3) / y := by
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have h_div : y / x ≤ Real.exp (y - x) := by
    have h1 : y / x = 1 + (y - x) / x := by field_simp [hx_pos.ne']; ring
    have h2 : (y - x) / x ≤ y - x := div_le_self (by linarith) hx
    have h3 : 1 + (y - x) ≤ Real.exp (y - x) := by linarith [Real.add_one_le_exp (y - x)]
    linarith
  have h_exp : Real.exp (y - x) = Real.exp (y - 3) / Real.exp (x - 3) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [h_exp] at h_div
  rw [div_le_div_iff₀ hx_pos hy_pos]
  have h_mul := (div_le_div_iff₀ hx_pos (Real.exp_pos (x - 3))).mp h_div
  linarith

private lemma neg_exp_bound_cubic {y : ℝ} (hy : 0 ≤ y) :
    1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
  have hsum := Real.sum_le_exp_of_nonneg hy 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  linarith

private lemma pos_exp_bound_quartic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * 5 / 96 := by
  have hb := Real.exp_bound' hx0 hx1 (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  linarith

private lemma eight_box_bound {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    (Real.exp (s - 3) / s) * (3 * Real.log (3 / (s - 1)) + 1) ≤ (91 / 100 : ℝ) := by
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s - 1 := by linarith
  have h_mono_step : ∀ a b : ℝ, 2 ≤ a → a ≤ s → s ≤ b → b ≤ 4 →
      (Real.exp (s - 3) / s) * (3 * Real.log (3 / (s - 1)) + 1) ≤
        (Real.exp (b - 3) / b) * (3 * Real.log (3 / (a - 1)) + 1) := by
    intro a b ha2 has hsb hb4
    have ha1_pos : 0 < a - 1 := by linarith
    have hA : Real.exp (s - 3) / s ≤ Real.exp (b - 3) / b :=
      exp_sub_three_div_mono (by linarith) hsb
    have hB : 3 * Real.log (3 / (s - 1)) + 1 ≤ 3 * Real.log (3 / (a - 1)) + 1 := by
      have hlog : Real.log (3 / (s - 1)) ≤ Real.log (3 / (a - 1)) :=
        Real.log_le_log (div_pos (by norm_num) hs1_pos)
          (div_le_div_of_nonneg_left (by norm_num) ha1_pos (by linarith))
      linarith
    have hB_nn : 0 ≤ 3 * Real.log (3 / (s - 1)) + 1 := by
      have h3s : 1 ≤ 3 / (s - 1) := (one_le_div hs1_pos).mpr (by linarith)
      linarith [Real.log_nonneg h3s]
    exact mul_le_mul hA hB hB_nn (div_nonneg (Real.exp_pos _).le (by linarith))
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9
  have h3hi := Real.log_three_lt_d9
  have h5hi := Real.log_five_lt_d9
  rcases le_or_gt s (22 / 10 : ℝ) with h_b1 | h_a1
  · have h_step := h_mono_step 2 (22 / 10) (by norm_num) hs2 h_b1 (by norm_num)
    have hexp : Real.exp ((22 / 10 : ℝ) - 3) ≤ (1 / 2.205 : ℝ) := by
      have h1 : (2.205 : ℝ) ≤ Real.exp (8 / 10 : ℝ) := by
        calc (2.205 : ℝ) ≤ 1 + (8 / 10 : ℝ) + (8 / 10 : ℝ) ^ 2 / 2 + (8 / 10 : ℝ) ^ 3 / 6 := by norm_num
          _ ≤ Real.exp (8 / 10 : ℝ) := neg_exp_bound_cubic (by norm_num)
      rw [show (22 / 10 : ℝ) - 3 = -(8 / 10 : ℝ) by norm_num, Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h1
    have hlog : Real.log (3 / ((2 : ℝ) - 1)) ≤ 1.0986122888 := by
      rw [show (3 : ℝ) / ((2 : ℝ) - 1) = 3 by norm_num]; exact h3hi.le
    have hA : Real.exp ((22 / 10 : ℝ) - 3) / (22 / 10 : ℝ) ≤ (1 / 2.205 : ℝ) / (22 / 10 : ℝ) :=
      div_le_div_of_nonneg_right hexp (by norm_num)
    have hB_nn : 0 ≤ 3 * Real.log (3 / ((2 : ℝ) - 1)) + 1 := by
      rw [show (3 : ℝ) / ((2 : ℝ) - 1) = 3 by norm_num]; linarith
    calc (Real.exp (s - 3) / s) * (3 * Real.log (3 / (s - 1)) + 1)
        ≤ (Real.exp ((22 / 10 : ℝ) - 3) / (22 / 10 : ℝ)) * (3 * Real.log (3 / ((2 : ℝ) - 1)) + 1) := h_step
      _ ≤ ((1 / 2.205 : ℝ) / (22 / 10 : ℝ)) * (3 * 1.0986122888 + 1) :=
          mul_le_mul hA (by linarith [hlog]) hB_nn (by positivity)
      _ ≤ 91 / 100 := by norm_num
  rcases le_or_gt s (245 / 100 : ℝ) with h_b2 | h_a2
  · have h_step := h_mono_step (22 / 10) (245 / 100) (by norm_num) h_a1.le h_b2 (by norm_num)
    have hexp : Real.exp ((245 / 100 : ℝ) - 3) ≤ (1 / 1.7289 : ℝ) := by
      have h1 : (1.7289 : ℝ) ≤ Real.exp (55 / 100 : ℝ) := by
        calc (1.7289 : ℝ) ≤ 1 + (55 / 100 : ℝ) + (55 / 100 : ℝ) ^ 2 / 2 + (55 / 100 : ℝ) ^ 3 / 6 := by norm_num
          _ ≤ Real.exp (55 / 100 : ℝ) := neg_exp_bound_cubic (by norm_num)
      rw [show (245 / 100 : ℝ) - 3 = -(55 / 100 : ℝ) by norm_num, Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h1
    have hlog : Real.log (3 / ((22 / 10 : ℝ) - 1)) ≤ 1.6094379126 - 0.6931471803 := by
      rw [show (3 : ℝ) / ((22 / 10 : ℝ) - 1) = 5 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
      linarith
    have hA : Real.exp ((245 / 100 : ℝ) - 3) / (245 / 100 : ℝ) ≤ (1 / 1.7289 : ℝ) / (245 / 100 : ℝ) :=
      div_le_div_of_nonneg_right hexp (by norm_num)
    have hB_nn : 0 ≤ 3 * Real.log (3 / ((22 / 10 : ℝ) - 1)) + 1 := by
      have : (1 : ℝ) ≤ 3 / ((22 / 10 : ℝ) - 1) := by norm_num
      linarith [Real.log_nonneg this]
    calc (Real.exp (s - 3) / s) * (3 * Real.log (3 / (s - 1)) + 1)
        ≤ (Real.exp ((245 / 100 : ℝ) - 3) / (245 / 100 : ℝ)) * (3 * Real.log (3 / ((22 / 10 : ℝ) - 1)) + 1) := h_step
      _ ≤ ((1 / 1.7289 : ℝ) / (245 / 100 : ℝ)) * (3 * (1.6094379126 - 0.6931471803) + 1) :=
          mul_le_mul hA (by linarith [hlog]) hB_nn (by positivity)
      _ ≤ 91 / 100 := by norm_num
  rcases le_or_gt s (275 / 100 : ℝ) with h_b3 | h_a3
  · have h_step := h_mono_step (245 / 100) (275 / 100) (by norm_num) h_a2.le h_b3 (by norm_num)
    have hexp : Real.exp ((275 / 100 : ℝ) - 3) ≤ (1 / 1.283 : ℝ) := by
      have h1 : (1.283 : ℝ) ≤ Real.exp (25 / 100 : ℝ) := by
        calc (1.283 : ℝ) ≤ 1 + (25 / 100 : ℝ) + (25 / 100 : ℝ) ^ 2 / 2 + (25 / 100 : ℝ) ^ 3 / 6 := by norm_num
          _ ≤ Real.exp (25 / 100 : ℝ) := neg_exp_bound_cubic (by norm_num)
      rw [show (275 / 100 : ℝ) - 3 = -(25 / 100 : ℝ) by norm_num, Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h1
    have hlog : Real.log (3 / ((245 / 100 : ℝ) - 1)) ≤ 0.6931471808 + 1 / 29 := by
      have h1 : (3 : ℝ) / ((245 / 100 : ℝ) - 1) = 2 * (30 / 29) := by norm_num
      rw [h1, Real.log_mul (by norm_num) (by norm_num)]
      have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 30 / 29)
      linarith
    have hA : Real.exp ((275 / 100 : ℝ) - 3) / (275 / 100 : ℝ) ≤ (1 / 1.283 : ℝ) / (275 / 100 : ℝ) :=
      div_le_div_of_nonneg_right hexp (by norm_num)
    have hB_nn : 0 ≤ 3 * Real.log (3 / ((245 / 100 : ℝ) - 1)) + 1 := by
      have : (1 : ℝ) ≤ 3 / ((245 / 100 : ℝ) - 1) := by norm_num
      linarith [Real.log_nonneg this]
    calc (Real.exp (s - 3) / s) * (3 * Real.log (3 / (s - 1)) + 1)
        ≤ (Real.exp ((275 / 100 : ℝ) - 3) / (275 / 100 : ℝ)) * (3 * Real.log (3 / ((245 / 100 : ℝ) - 1)) + 1) := h_step
      _ ≤ ((1 / 1.283 : ℝ) / (275 / 100 : ℝ)) * (3 * (0.6931471808 + 1 / 29) + 1) := by gcongr
      _ ≤ 91 / 100 := by norm_num
  rcases le_or_gt s (3 : ℝ) with h_b4 | h_a4
  · have h_step := h_mono_step (275 / 100) 3 (by norm_num) h_a3.le h_b4 (by norm_num)
    have hlog : Real.log (3 / ((275 / 100 : ℝ) - 1)) ≤ (1.0986122888 - 0.6931471803) + 1 / 7 := by
      have h1 : (3 : ℝ) / ((275 / 100 : ℝ) - 1) = (3 / 2) * (8 / 7) := by norm_num
      rw [h1, Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
      have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 7)
      linarith
    have hA : Real.exp ((3 : ℝ) - 3) / 3 = 1 / 3 := by simp
    have hB_nn : 0 ≤ 3 * Real.log (3 / ((275 / 100 : ℝ) - 1)) + 1 := by
      have : (1 : ℝ) ≤ 3 / ((275 / 100 : ℝ) - 1) := by norm_num
      linarith [Real.log_nonneg this]
    calc (Real.exp (s - 3) / s) * (3 * Real.log (3 / (s - 1)) + 1)
        ≤ (Real.exp ((3 : ℝ) - 3) / 3) * (3 * Real.log (3 / ((275 / 100 : ℝ) - 1)) + 1) := h_step
      _ ≤ (1 / 3 : ℝ) * (3 * ((1.0986122888 - 0.6931471803) + 1 / 7) + 1) := by
          rw [hA]; gcongr
      _ ≤ 91 / 100 := by norm_num
  rcases le_or_gt s (325 / 100 : ℝ) with h_b5 | h_a5
  · have h_step := h_mono_step 3 (325 / 100) (by norm_num) h_a4.le h_b5 (by norm_num)
    have hexp : Real.exp ((325 / 100 : ℝ) - 3) ≤ 1.2841 := by
      have h1 := pos_exp_bound_quartic (x := (25 / 100 : ℝ)) (by norm_num) (by norm_num)
      rw [show (325 / 100 : ℝ) - 3 = 25 / 100 by norm_num]
      linarith
    have hlog : Real.log (3 / ((3 : ℝ) - 1)) ≤ 1.0986122888 - 0.6931471803 := by
      rw [show (3 : ℝ) / ((3 : ℝ) - 1) = 3 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
      linarith
    have hA : Real.exp ((325 / 100 : ℝ) - 3) / (325 / 100 : ℝ) ≤ 1.2841 / (325 / 100 : ℝ) :=
      div_le_div_of_nonneg_right hexp (by norm_num)
    have hB_nn : 0 ≤ 3 * Real.log (3 / ((3 : ℝ) - 1)) + 1 := by
      have : (1 : ℝ) ≤ 3 / ((3 : ℝ) - 1) := by norm_num
      linarith [Real.log_nonneg this]
    calc (Real.exp (s - 3) / s) * (3 * Real.log (3 / (s - 1)) + 1)
        ≤ (Real.exp ((325 / 100 : ℝ) - 3) / (325 / 100 : ℝ)) * (3 * Real.log (3 / ((3 : ℝ) - 1)) + 1) := h_step
      _ ≤ (1.2841 / (325 / 100 : ℝ)) * (3 * (1.0986122888 - 0.6931471803) + 1) := by gcongr
      _ ≤ 91 / 100 := by norm_num
  rcases le_or_gt s (35 / 10 : ℝ) with h_b6 | h_a6
  · have h_step := h_mono_step (325 / 100) (35 / 10) (by norm_num) h_a5.le h_b6 (by norm_num)
    have hexp : Real.exp ((35 / 10 : ℝ) - 3) ≤ 1.6491 := by
      have h1 := pos_exp_bound_quartic (x := (5 / 10 : ℝ)) (by norm_num) (by norm_num)
      rw [show (35 / 10 : ℝ) - 3 = 5 / 10 by norm_num]
      linarith
    have hlog : Real.log (3 / ((325 / 100 : ℝ) - 1)) ≤ 2 * 0.6931471808 - 1.0986122885 := by
      have h1 : (3 : ℝ) / ((325 / 100 : ℝ) - 1) = (2 ^ 2) / 3 := by norm_num
      rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      linarith
    have hA : Real.exp ((35 / 10 : ℝ) - 3) / (35 / 10 : ℝ) ≤ 1.6491 / (35 / 10 : ℝ) :=
      div_le_div_of_nonneg_right hexp (by norm_num)
    have hB_nn : 0 ≤ 3 * Real.log (3 / ((325 / 100 : ℝ) - 1)) + 1 := by
      have : (1 : ℝ) ≤ 3 / ((325 / 100 : ℝ) - 1) := by norm_num
      linarith [Real.log_nonneg this]
    calc (Real.exp (s - 3) / s) * (3 * Real.log (3 / (s - 1)) + 1)
        ≤ (Real.exp ((35 / 10 : ℝ) - 3) / (35 / 10 : ℝ)) * (3 * Real.log (3 / ((325 / 100 : ℝ) - 1)) + 1) := h_step
      _ ≤ (1.6491 / (35 / 10 : ℝ)) * (3 * (2 * 0.6931471808 - 1.0986122885) + 1) := by gcongr
      _ ≤ 91 / 100 := by norm_num
  rcases le_or_gt s (375 / 100 : ℝ) with h_b7 | h_a7
  · have h_step := h_mono_step (35 / 10) (375 / 100) (by norm_num) h_a6.le h_b7 (by norm_num)
    have hexp : Real.exp ((375 / 100 : ℝ) - 3) ≤ 2.1181 := by
      have h1 := pos_exp_bound_quartic (x := (75 / 100 : ℝ)) (by norm_num) (by norm_num)
      rw [show (375 / 100 : ℝ) - 3 = 75 / 100 by norm_num]
      linarith
    have hlog : Real.log (3 / ((35 / 10 : ℝ) - 1)) ≤ 1 / 5 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / ((35 / 10 : ℝ) - 1))
      linarith
    have hA : Real.exp ((375 / 100 : ℝ) - 3) / (375 / 100 : ℝ) ≤ 2.1181 / (375 / 100 : ℝ) :=
      div_le_div_of_nonneg_right hexp (by norm_num)
    have hB_nn : 0 ≤ 3 * Real.log (3 / ((35 / 10 : ℝ) - 1)) + 1 := by
      have : (1 : ℝ) ≤ 3 / ((35 / 10 : ℝ) - 1) := by norm_num
      linarith [Real.log_nonneg this]
    calc (Real.exp (s - 3) / s) * (3 * Real.log (3 / (s - 1)) + 1)
        ≤ (Real.exp ((375 / 100 : ℝ) - 3) / (375 / 100 : ℝ)) * (3 * Real.log (3 / ((35 / 10 : ℝ) - 1)) + 1) := h_step
      _ ≤ (2.1181 / (375 / 100 : ℝ)) * (3 * (1 / 5 : ℝ) + 1) := by gcongr
      _ ≤ 91 / 100 := by norm_num
  · have h_step := h_mono_step (375 / 100) 4 (by norm_num) h_a7.le hs4 (by norm_num)
    have hexp : Real.exp ((4 : ℝ) - 3) ≤ 2.7182818286 := by
      rw [show (4 : ℝ) - 3 = 1 by norm_num]; exact Real.exp_one_lt_d9.le
    have hlog : Real.log (3 / ((375 / 100 : ℝ) - 1)) ≤ 1 / 11 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / ((375 / 100 : ℝ) - 1))
      linarith
    have hA : Real.exp ((4 : ℝ) - 3) / 4 ≤ 2.7182818286 / 4 :=
      div_le_div_of_nonneg_right hexp (by norm_num)
    have hB_nn : 0 ≤ 3 * Real.log (3 / ((375 / 100 : ℝ) - 1)) + 1 := by
      have : (1 : ℝ) ≤ 3 / ((375 / 100 : ℝ) - 1) := by norm_num
      linarith [Real.log_nonneg this]
    calc (Real.exp (s - 3) / s) * (3 * Real.log (3 / (s - 1)) + 1)
        ≤ (Real.exp ((4 : ℝ) - 3) / 4) * (3 * Real.log (3 / ((375 / 100 : ℝ) - 1)) + 1) := h_step
      _ ≤ (2.7182818286 / 4) * (3 * (1 / 11 : ℝ) + 1) := by gcongr
      _ ≤ 91 / 100 := by norm_num

private lemma uPlus_contract {s b : ℝ} (hs : 2 ≤ s) (hsb : s ≤ b) :
    (1 / s) * ∫ t in s..b, uPlus (t - 1) ≤ (91 / 100 : ℝ) * uMinus s := by
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s - 1 := by linarith
  by_cases hs4 : 4 ≤ s
  · have h_eq : ∫ t in s..b, uPlus (t - 1) = ∫ t in s..b, Real.exp (-(t - 1)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hsb] at ht
      have ht3 : 3 ≤ t - 1 := by linarith [ht.1, hs4]
      unfold uPlus; simp only [not_lt.mpr ht3, ↓reduceIte]
    have h_int : ∫ t in s..b, Real.exp (-(t - 1)) = Real.exp (-(s - 1)) - Real.exp (-(b - 1)) := by
      have hd : ∀ t ∈ Set.uIcc s b, HasDerivAt (fun x : ℝ ↦ -Real.exp (-(x - 1))) (Real.exp (-(t - 1))) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ ↦ -(x - 1)) (-1) t := by
          simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).fun_neg
        refine (h1.exp.fun_neg).congr_deriv ?_; ring
      have hcont : Continuous (fun t : ℝ ↦ Real.exp (-(t - 1))) :=
        Real.continuous_exp.comp (continuous_neg.comp (continuous_id.sub continuous_const))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
      ring
    have h_int_le : ∫ t in s..b, uPlus (t - 1) ≤ Real.exp 1 * Real.exp (-s) := by
      rw [h_eq, h_int]
      have h1 : Real.exp (-(s - 1)) = Real.exp 1 * Real.exp (-s) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith [Real.exp_pos (-(b - 1))]
    have he1 : Real.exp 1 / 4 ≤ (91 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
    unfold uMinus
    calc (1 / s) * ∫ t in s..b, uPlus (t - 1)
        ≤ (1 / s) * (Real.exp 1 * Real.exp (-s)) := by gcongr
      _ ≤ (1 / 4) * (Real.exp 1 * Real.exp (-s)) := by gcongr
      _ = (Real.exp 1 / 4) * Real.exp (-s) := by ring
      _ ≤ (91 / 100 : ℝ) * Real.exp (-s) := by gcongr
  · have hs_le4 : s ≤ 4 := le_of_not_ge hs4
    set m := min b 4
    have hsm : s ≤ m := le_min hsb hs_le4
    have hmb : m ≤ b := min_le_left b 4
    have hm4 : m ≤ 4 := min_le_right b 4
    have hu_int : IntervalIntegrable (fun t : ℝ ↦ uPlus (t - 1)) volume s b := by
      have h_comp : ContinuousOn (fun t : ℝ ↦ uPlus (t - 1)) (Set.Icc s b) :=
        uPlus_cont.comp (continuous_id.sub continuous_const).continuousOn
          fun t ht ↦ show (1 : ℝ) ≤ t - 1 by linarith [ht.1, hs]
      exact h_comp.intervalIntegrable_of_Icc hsb
    have hu_int1 : IntervalIntegrable (fun t : ℝ ↦ uPlus (t - 1)) volume s m :=
      hu_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le hsb]; exact ⟨hsm, hmb⟩))
    have hu_int2 : IntervalIntegrable (fun t : ℝ ↦ uPlus (t - 1)) volume m b :=
      hu_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hsb]; exact ⟨hsm, hmb⟩) Set.right_mem_uIcc)
    have h_split := intervalIntegral.integral_add_adjacent_intervals hu_int1 hu_int2
    have h_part1 :
        ∫ t in s..m, uPlus (t - 1) ≤ 3 * Real.exp (-3) * Real.log (3 / (s - 1)) := by
      have h_eq1 : ∫ t in s..m, uPlus (t - 1) =
          ∫ t in s..m, (3 * Real.exp (-3)) / (t - 1) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hsm] at ht
        rcases eq_or_lt_of_le (ht.2.trans hm4) with h4 | hlt4
        · unfold uPlus
          have ht3 : t - 1 = 3 := by linarith
          rw [ht3]; simp
        · unfold uPlus
          simp only [show t - 1 < 3 by linarith, ↓reduceIte]; ring
      have hd : ∀ t ∈ Set.uIcc s m,
          HasDerivAt (fun x : ℝ ↦ 3 * Real.exp (-3) * Real.log (x - 1))
            ((3 * Real.exp (-3)) / (t - 1)) t := by
        intro t ht
        rw [Set.uIcc_of_le hsm] at ht
        have ht1 : 0 < t - 1 := by linarith [ht.1]
        have h1 := ((Real.hasDerivAt_log ht1.ne').comp t ((hasDerivAt_id t).sub_const 1)).const_mul
          (3 * Real.exp (-3))
        refine h1.congr_deriv ?_; ring
      have hcont : ContinuousOn (fun t : ℝ ↦ (3 * Real.exp (-3)) / (t - 1)) (Set.Icc s m) :=
        continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun t ht ↦
          ne_of_gt (by linarith [ht.1] : (0 : ℝ) < t - 1)
      rw [h_eq1, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc hsm)]
      have hm1_pos : 0 < m - 1 := by linarith
      have hm1_le3 : m - 1 ≤ 3 := by linarith
      rw [← mul_sub, ← Real.log_div hm1_pos.ne' hs1_pos.ne']
      gcongr
    have h_part2 : ∫ t in m..b, uPlus (t - 1) ≤ Real.exp (-3) := by
      rcases le_or_gt b 4 with hb4 | hb4
      · have hm_eq : m = b := min_eq_left hb4
        rw [hm_eq, intervalIntegral.integral_same]
        exact (Real.exp_pos _).le
      · have hm_eq : m = 4 := min_eq_right hb4.le
        rw [hm_eq]
        have h_eq2 : ∫ t in (4 : ℝ)..b, uPlus (t - 1) = ∫ t in (4 : ℝ)..b, Real.exp (-(t - 1)) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le hb4.le] at ht
          unfold uPlus; simp only [show ¬(t - 1 < 3) by linarith [ht.1], ↓reduceIte]
        have hd : ∀ t ∈ Set.uIcc (4 : ℝ) b,
            HasDerivAt (fun x : ℝ ↦ -Real.exp (-(x - 1))) (Real.exp (-(t - 1))) t := by
          intro t _
          have h1 : HasDerivAt (fun x : ℝ ↦ -(x - 1)) (-1) t := by
            simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).fun_neg
          refine (h1.exp.fun_neg).congr_deriv ?_; ring
        have hcont : Continuous (fun t : ℝ ↦ Real.exp (-(t - 1))) :=
          Real.continuous_exp.comp (continuous_neg.comp (continuous_id.sub continuous_const))
        rw [h_eq2, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
        have h4 : Real.exp (-((4 : ℝ) - 1)) = Real.exp (-3) := by norm_num
        linarith [Real.exp_pos (-(b - 1))]
    have h_sum_le :
        ∫ t in s..b, uPlus (t - 1) ≤
          Real.exp (-3) * (3 * Real.log (3 / (s - 1)) + 1) := by
      linarith
    have h_id :
        (1 / s) * (Real.exp (-3) * (3 * Real.log (3 / (s - 1)) + 1)) =
          ((Real.exp (s - 3) / s) * (3 * Real.log (3 / (s - 1)) + 1)) * Real.exp (-s) := by
      have hexp : Real.exp (-3) = Real.exp (s - 3) * Real.exp (-s) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    have h_box := eight_box_bound hs hs_le4
    unfold uMinus
    calc (1 / s) * ∫ t in s..b, uPlus (t - 1)
        ≤ (1 / s) * (Real.exp (-3) * (3 * Real.log (3 / (s - 1)) + 1)) := by gcongr
      _ = ((Real.exp (s - 3) / s) * (3 * Real.log (3 / (s - 1)) + 1)) * Real.exp (-s) := h_id
      _ ≤ (91 / 100 : ℝ) * Real.exp (-s) := by gcongr

/-! ### Barrier Helper Lemmas & Lemma 3 (Universal Fundamental Lemma) -/

private lemma riPhiUpper_at_four : riPhiUpper 4 = 1 + 1 / 40 := by
  obtain ⟨hU_cont, _, _, _, _, _⟩ := riPhi_continuous_mono_and_range
  have h1 : Tendsto riPhiUpper (𝓝[>] (4 : ℝ)) (𝓝 (riPhiUpper 4)) :=
    (hU_cont 4 (by norm_num : (4 : ℝ) ∈ Set.Ici 1)).mono_left
      (nhdsWithin_mono 4 fun t (ht : 4 < t) ↦ show (1 : ℝ) ≤ t by linarith)
  have h_cont2 : Continuous (fun t : ℝ ↦ 1 + (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 4))) :=
    continuous_const.add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))
  have h2 : Tendsto (fun t : ℝ ↦ 1 + (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 4)))
      (𝓝[>] (4 : ℝ)) (𝓝 (1 + 1 / 40)) := by
    have ht := (h_cont2.tendsto 4).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 4))
    simpa using ht
  have h_eq : (fun t : ℝ ↦ 1 + (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 4))) =ᶠ[𝓝[>] (4 : ℝ)]
      riPhiUpper := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht4 : 4 < t := ht
    unfold riPhiUpper
    simp only [show ¬(t ≤ 3) by linarith, show ¬(t ≤ 4) by linarith, ↓reduceIte]
  exact tendsto_nhds_unique h1 (h2.congr' h_eq)

private lemma riPhiLower_at_four : riPhiLower 4 = 1 - 1 / 40 := by
  obtain ⟨_, _, _, hL_cont, _, _⟩ := riPhi_continuous_mono_and_range
  have h1 : Tendsto riPhiLower (𝓝[>] (4 : ℝ)) (𝓝 (riPhiLower 4)) :=
    (hL_cont 4 (by norm_num : (4 : ℝ) ∈ Set.Ici 2)).mono_left
      (nhdsWithin_mono 4 fun t (ht : 4 < t) ↦ show (2 : ℝ) ≤ t by linarith)
  have h_cont2 : Continuous (fun t : ℝ ↦ 1 - (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 4))) :=
    continuous_const.sub (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))
  have h2 : Tendsto (fun t : ℝ ↦ 1 - (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 4)))
      (𝓝[>] (4 : ℝ)) (𝓝 (1 - 1 / 40)) := by
    have ht := (h_cont2.tendsto 4).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 4))
    simpa using ht
  have h_eq : (fun t : ℝ ↦ 1 - (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 4))) =ᶠ[𝓝[>] (4 : ℝ)]
      riPhiLower := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht4 : 4 < t := ht
    unfold riPhiLower
    simp only [show ¬(t ≤ 4) by linarith, ↓reduceIte]
  exact tendsto_nhds_unique h1 (h2.congr' h_eq)

private lemma riPhiUpper_sub_one_pos {s : ℝ} (hs : 1 ≤ s) : 0 < riPhiUpper s - 1 := by
  obtain ⟨_, hU_anti, _, _, _, _⟩ := riPhi_continuous_mono_and_range
  by_cases hs4 : s ≤ 4
  · have h := hU_anti hs (by norm_num : (4 : ℝ) ∈ Set.Ici 1) hs4
    rw [riPhiUpper_at_four] at h
    linarith
  · have hgt : 4 < s := lt_of_not_ge hs4
    unfold riPhiUpper
    simp only [show ¬(s ≤ 3) by linarith, show ¬(s ≤ 4) by linarith, ↓reduceIte]
    linarith [Real.exp_pos (-(23 / 10 : ℝ) * (s - 4))]

private lemma one_sub_riPhiLower_pos {s : ℝ} (hs : 2 ≤ s) : 0 < 1 - riPhiLower s := by
  obtain ⟨_, _, _, _, hL_mono, _⟩ := riPhi_continuous_mono_and_range
  by_cases hs4 : s ≤ 4
  · have h := hL_mono hs (by norm_num : (4 : ℝ) ∈ Set.Ici 2) hs4
    rw [riPhiLower_at_four] at h
    linarith
  · have hgt : 4 < s := lt_of_not_ge hs4
    unfold riPhiLower
    simp only [show ¬(s ≤ 4) by linarith, ↓reduceIte]
    linarith [Real.exp_pos (-(23 / 10 : ℝ) * (s - 4))]

private lemma riPhiUpper_sub_one_le_three {s : ℝ} (hs : 1 ≤ s) : riPhiUpper s - 1 ≤ 3 := by
  obtain ⟨_, hU_anti, _, _, _, _⟩ := riPhi_continuous_mono_and_range
  have h := hU_anti (by norm_num : (1 : ℝ) ∈ Set.Ici 1) hs hs
  have h1 : riPhiUpper 1 = riM := by unfold riPhiUpper; simp
  obtain ⟨_, hM_hi, _⟩ := riM_and_riDeltaL_bounds
  linarith

private lemma one_sub_riPhiLower_le_two {s : ℝ} (hs : 2 ≤ s) : 1 - riPhiLower s ≤ 2 := by
  obtain ⟨_, _, _, _, hL_mono, _⟩ := riPhi_continuous_mono_and_range
  have h := hL_mono (by norm_num : (2 : ℝ) ∈ Set.Ici 2) hs hs
  have h2 : riPhiLower 2 = -riDeltaL / 2 := by
    unfold riPhiLower; norm_num [Real.log_one]
  obtain ⟨_, _, _, hdL_hi, _⟩ := riM_and_riDeltaL_bounds
  linarith

private lemma mul_riPhiUpper_sub_one_le {s : ℝ} (hs : 3 ≤ s) :
    s * (riPhiUpper s - 1) ≤ riM - 3 := by
  obtain ⟨h_int_u, _⟩ := riPhi_integral_inequalities
  obtain ⟨_, _, _, _, _, hL_le1⟩ := riPhi_continuous_mono_and_range
  have hi := h_int_u 3 s (le_refl 3) hs
  have h_le : ∫ t in (3 : ℝ)..s, riPhiLower (t - 1) ≤ s - 3 := by
    have hconst : ∫ t in (3 : ℝ)..s, (1 : ℝ) = s - 3 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    conv_rhs => rw [← hconst]
    have hcont : ContinuousOn (fun t : ℝ ↦ riPhiLower (t - 1)) (Set.Icc 3 s) := by
      obtain ⟨_, _, _, hL_cont, _, _⟩ := riPhi_continuous_mono_and_range
      exact hL_cont.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ show (2 : ℝ) ≤ t - 1 by linarith [ht.1]
    refine intervalIntegral.integral_mono_on hs (hcont.intervalIntegrable_of_Icc hs)
      (_root_.intervalIntegrable_const (c := (1 : ℝ)) (μ := volume)) fun t ht ↦ ?_
    exact hL_le1 (t - 1) (by linarith [ht.1])
  have hU3 : riPhiUpper 3 = riM / 3 := by unfold riPhiUpper; simp
  rw [hU3] at hi
  linarith

private lemma riPhi_tail_int_le {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    (1 / a) * ∫ t in a..b, (1 - riPhiLower (t - 1)) ≤
      (riPhiUpper a - 1) - (b / a) * (riPhiUpper b - 1) := by
  obtain ⟨h_int_u, _⟩ := riPhi_integral_inequalities
  have hi := h_int_u a b ha hab
  have ha_pos : 0 < a := by linarith
  have h_sub : ∫ t in a..b, (1 - riPhiLower (t - 1)) =
      (b - a) - ∫ t in a..b, riPhiLower (t - 1) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ riPhiLower (t - 1)) (Set.Icc a b) := by
      obtain ⟨_, _, _, hL_cont, _, _⟩ := riPhi_continuous_mono_and_range
      exact hL_cont.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ show (2 : ℝ) ≤ t - 1 by linarith [ht.1, ha]
    rw [intervalIntegral.integral_sub
      (_root_.intervalIntegrable_const (c := (1 : ℝ)) (μ := volume))
      (hcont.intervalIntegrable_of_Icc hab),
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [h_sub]
  have h1 : ∫ t in a..b, (1 - riPhiLower (t - 1)) ≤ a * (riPhiUpper a - 1) - b * (riPhiUpper b - 1) := by
    linarith
  rw [h_sub] at h1
  calc (1 / a) * ((b - a) - ∫ t in a..b, riPhiLower (t - 1))
      ≤ (1 / a) * (a * (riPhiUpper a - 1) - b * (riPhiUpper b - 1)) := by gcongr
    _ = (riPhiUpper a - 1) - (b / a) * (riPhiUpper b - 1) := by
        field_simp [ha_pos.ne']

private lemma riPhiUpper_tail_int_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (1 / a) * ∫ t in a..b, (riPhiUpper (t - 1) - 1) ≤
      (1 - riPhiLower a) - (b / a) * (1 - riPhiLower b) := by
  obtain ⟨_, h_int_l⟩ := riPhi_integral_inequalities
  have hi := h_int_l a b ha hab
  have ha_pos : 0 < a := by linarith
  have h_sub : ∫ t in a..b, (riPhiUpper (t - 1) - 1) =
      (∫ t in a..b, riPhiUpper (t - 1)) - (b - a) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ riPhiUpper (t - 1)) (Set.Icc a b) := by
      obtain ⟨hU_cont, _, _, _, _, _⟩ := riPhi_continuous_mono_and_range
      exact hU_cont.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ show (1 : ℝ) ≤ t - 1 by linarith [ht.1, ha]
    rw [intervalIntegral.integral_sub
      (hcont.intervalIntegrable_of_Icc hab)
      (_root_.intervalIntegrable_const (c := (1 : ℝ)) (μ := volume)),
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have h1 : ∫ t in a..b, (riPhiUpper (t - 1) - 1) ≤ a * (1 - riPhiLower a) - b * (1 - riPhiLower b) := by
    linarith
  calc (1 / a) * ∫ t in a..b, (riPhiUpper (t - 1) - 1)
      ≤ (1 / a) * (a * (1 - riPhiLower a) - b * (1 - riPhiLower b)) := by gcongr
    _ = (1 - riPhiLower a) - (b / a) * (1 - riPhiLower b) := by
        field_simp [ha_pos.ne']

private lemma sum_divisors_moebius_div (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) =
      ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hqS ih =>
    have hq : q.Prime := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    set P := ∏ p ∈ S, p
    have hP_pos : 0 < P := Finset.prod_pos fun p hp ↦ (hS' p hp).pos
    have hqP_cop : Nat.Coprime q P := by
      rw [Nat.Prime.coprime_iff_not_dvd hq]
      intro hdvd
      have h_dvd_prod : ∀ T : Finset ℕ, q ∣ ∏ p ∈ T, p → ∃ p ∈ T, q ∣ p := by
        intro T hT
        induction T using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty, Nat.dvd_one] at hT
          exact absurd hT hq.ne_one
        | @insert a T ha ih =>
          rw [Finset.prod_insert ha] at hT
          rcases hq.dvd_mul.mp hT with ha_d | hT_d
          · exact ⟨a, Finset.mem_insert_self a T, ha_d⟩
          · obtain ⟨p, hpT, hqp⟩ := ih hT_d
            exact ⟨p, Finset.mem_insert_of_mem hpT, hqp⟩
      obtain ⟨p, hpS, hqp⟩ := h_dvd_prod S hdvd
      have hp := hS' p hpS
      rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqp] at hqS
      exact hqS hpS
    have h_div_eq : (q * P).divisors = P.divisors ∪ P.divisors.image (q * ·) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hd_dvd, hne⟩
        by_cases hqd : q ∣ d
        · obtain ⟨e, rfl⟩ := hqd
          refine Or.inr ⟨e, ⟨?_, ?_⟩, rfl⟩
          · exact Nat.dvd_of_mul_dvd_mul_left hq.pos hd_dvd
          · exact hP_pos.ne'
        · refine Or.inl ⟨?_, hP_pos.ne'⟩
          have hqd_cop : Nat.Coprime d q := (hq.coprime_iff_not_dvd.mpr hqd).symm
          exact hqd_cop.dvd_of_dvd_mul_left hd_dvd
      · rintro (⟨hd_dvd, _⟩ | ⟨e, ⟨he_dvd, _⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hd_dvd q, mul_ne_zero hq.ne_zero hP_pos.ne'⟩
        · exact ⟨Nat.mul_dvd_mul_left q he_dvd, mul_ne_zero hq.ne_zero hP_pos.ne'⟩
    have h_disj : Disjoint P.divisors (P.divisors.image (q * ·)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rw [Finset.mem_image] at hd2
      obtain ⟨e, _, rfl⟩ := hd2
      have hd_dvd : q * e ∣ P := (Nat.mem_divisors.mp hd1).1
      have hq_dvd_P : q ∣ P := dvd_trans (dvd_mul_right q e) hd_dvd
      exact (Nat.Prime.coprime_iff_not_dvd hq).mp hqP_cop hq_dvd_P
    rw [Finset.prod_insert hqS, Finset.prod_insert hqS]
    change ∑ d ∈ (q * P).divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) = _
    rw [h_div_eq, Finset.sum_union h_disj, Finset.sum_image]
    · have h_img :
          ∑ e ∈ P.divisors, (ArithmeticFunction.moebius (q * e) : ℝ) / ((q * e : ℕ) : ℝ) =
            -(1 / (q : ℝ)) * ∑ e ∈ P.divisors, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have he_dvd : e ∣ P := (Nat.mem_divisors.mp he).1
        have hqe_cop : Nat.Coprime q e := hqP_cop.coprime_dvd_right he_dvd
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hqe_cop,
          ArithmeticFunction.moebius_apply_prime hq, Int.cast_mul, Int.cast_neg, Int.cast_one,
          Nat.cast_mul]
        ring
      rw [h_img, ih hS']
      ring
    · intro x _ y _ hxy
      exact mul_left_cancel₀ hq.ne_zero hxy

private lemma exp_23_div_10_gt : (9 : ℝ) < Real.exp (23 / 10 : ℝ) := by
  have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h310 : (1.34 : ℝ) ≤ Real.exp (3 / 10 : ℝ) := by
    calc (1.34 : ℝ) ≤ 1 + (3 / 10 : ℝ) + (3 / 10 : ℝ) ^ 2 / 2 := by norm_num
      _ ≤ Real.exp (3 / 10 : ℝ) := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10) 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
          linarith
  have h_split : Real.exp (23 / 10 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp (3 / 10 : ℝ) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
  rw [h_split]
  nlinarith

private lemma tail_moment_exp_le {s s₀ : ℝ} (hs : 10 ≤ s) (hss₀ : s ≤ s₀) :
    ∫ t in s..s₀, t * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5))) ≤
      s * (Real.exp (23 / 10 : ℝ) * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 4)))) := by
  let lam : ℝ := 23 / 10
  have hlam : 0 < lam := by norm_num
  let F : ℝ → ℝ := fun t ↦ -(1 / 40 : ℝ) * (t / lam + 1 / lam ^ 2) * Real.exp (-lam * (t - 5))
  have hd : ∀ t ∈ Set.uIcc s s₀,
      HasDerivAt F (t * ((1 / 40 : ℝ) * Real.exp (-lam * (t - 5)))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(1 / 40 : ℝ) * (x / lam + 1 / lam ^ 2))
        (-(1 / 40 : ℝ) * (1 / lam)) t := by
      have h := (((hasDerivAt_id' t).div_const lam).add_const (1 / lam ^ 2)).const_mul (-(1 / 40 : ℝ))
      simpa using h
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-lam * (x - 5)))
        (-lam * Real.exp (-lam * (t - 5))) t := by
      have h := (((hasDerivAt_id' t).sub_const (5 : ℝ)).const_mul (-lam)).exp
      refine h.congr_deriv ?_; ring
    refine (h1.mul h2).congr_deriv ?_
    dsimp [lam]
    field_simp
    ring
  have hcont : Continuous (fun t : ℝ ↦ t * ((1 / 40 : ℝ) * Real.exp (-lam * (t - 5)))) :=
    continuous_id.mul (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))
  rw [show ∫ t in s..s₀, t * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5))) =
      F s₀ - F s from intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  have hFs₀ : F s₀ ≤ 0 := by
    dsimp [F]
    have h1 : 0 ≤ (1 / 40 : ℝ) * (s₀ / lam + 1 / lam ^ 2) := by
      have : 0 ≤ s₀ := by linarith
      positivity
    nlinarith [Real.exp_pos (-lam * (s₀ - 5))]
  have h_lin : s / lam + 1 / lam ^ 2 ≤ s := by dsimp [lam]; linarith
  have h_exp_eq : Real.exp (-lam * (s - 5)) = Real.exp (23 / 10 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 4)) := by
    rw [← Real.exp_add]; congr 1; dsimp [lam]; ring
  calc F s₀ - F s ≤ -F s := by linarith
    _ = (1 / 40 : ℝ) * (s / lam + 1 / lam ^ 2) * Real.exp (-lam * (s - 5)) := by dsimp [F]; ring
    _ ≤ (1 / 40 : ℝ) * s * Real.exp (-lam * (s - 5)) := by gcongr
    _ = s * (Real.exp (23 / 10 : ℝ) * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 4)))) := by
        rw [h_exp_eq]; ring

private lemma tail_zero_moment_exp_le {s s₀ : ℝ} (_hss₀ : s ≤ s₀) :
    ∫ t in s..s₀, ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5))) ≤
      (10 / 23 : ℝ) * (Real.exp (23 / 10 : ℝ) * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 4)))) := by
  let F : ℝ → ℝ := fun t ↦ -(10 / 23 : ℝ) * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5)))
  have hd : ∀ t ∈ Set.uIcc s s₀,
      HasDerivAt F ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5))) t := by
    intro t _
    have h := ((((hasDerivAt_id' t).sub_const (5 : ℝ)).const_mul (-(23 / 10 : ℝ))).exp).const_mul
      (-(10 / 23 : ℝ) * (1 / 40 : ℝ))
    have h' : HasDerivAt F (-(10 / 23 : ℝ) * (1 / 40 : ℝ) *
        (Real.exp (-(23 / 10 : ℝ) * (t - 5)) * (-(23 / 10 : ℝ) * 1))) t := by
      dsimp [F]; simpa only [mul_assoc] using h
    refine h'.congr_deriv ?_; ring
  have hcont : Continuous (fun t : ℝ ↦ (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5))) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  have hFs₀ : F s₀ ≤ 0 := by
    dsimp [F]
    nlinarith [Real.exp_pos (-(23 / 10 : ℝ) * (s₀ - 5))]
  have h_exp_eq : Real.exp (-(23 / 10 : ℝ) * (s - 5)) =
      Real.exp (23 / 10 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc F s₀ - F s ≤ -F s := by linarith
    _ = (10 / 23 : ℝ) * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 5))) := by dsimp [F]; ring
    _ = (10 / 23 : ℝ) * (Real.exp (23 / 10 : ℝ) * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 4)))) := by
        rw [h_exp_eq]; ring

private lemma tail_moment_le_six {a b : ℝ} (ha : 5 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, t * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5))) ≤ 1 := by
  let lam : ℝ := 23 / 10
  have hlam : 0 < lam := by norm_num
  let F : ℝ → ℝ := fun t ↦ -(1 / 40 : ℝ) * (t / lam + 1 / lam ^ 2) * Real.exp (-lam * (t - 5))
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt F (t * ((1 / 40 : ℝ) * Real.exp (-lam * (t - 5)))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(1 / 40 : ℝ) * (x / lam + 1 / lam ^ 2))
        (-(1 / 40 : ℝ) * (1 / lam)) t := by
      have h := (((hasDerivAt_id' t).div_const lam).add_const (1 / lam ^ 2)).const_mul (-(1 / 40 : ℝ))
      simpa using h
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-lam * (x - 5)))
        (-lam * Real.exp (-lam * (t - 5))) t := by
      have h := (((hasDerivAt_id' t).sub_const (5 : ℝ)).const_mul (-lam)).exp
      refine h.congr_deriv ?_; ring
    refine (h1.mul h2).congr_deriv ?_
    dsimp [lam]; field_simp; ring
  have hcont : Continuous (fun t : ℝ ↦ t * ((1 / 40 : ℝ) * Real.exp (-lam * (t - 5)))) :=
    continuous_id.mul (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))
  rw [show ∫ t in a..b, t * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5))) =
      F b - F a from intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  have hFb : F b ≤ 0 := by
    dsimp [F]
    have hb0 : 0 ≤ b := by linarith
    have h1 : 0 ≤ (1 / 40 : ℝ) * (b / lam + 1 / lam ^ 2) := by positivity
    nlinarith [Real.exp_pos (-lam * (b - 5))]
  have ha_exp : (a / lam + 1 / lam ^ 2) * Real.exp (-lam * (a - 5)) ≤ 40 := by
    have h1 : 1 + 2 * (a - 5) ≤ Real.exp (2 * (a - 5)) := by
      linarith [Real.add_one_le_exp (2 * (a - 5))]
    have h2 : Real.exp (2 * (a - 5)) ≤ Real.exp (lam * (a - 5)) :=
      Real.exp_le_exp.mpr (by dsimp [lam]; linarith)
    have h3 : (1 + 2 * (a - 5)) * Real.exp (-lam * (a - 5)) ≤ 1 := by
      rw [show -lam * (a - 5) = -(lam * (a - 5)) by ring, Real.exp_neg]
      exact mul_inv_le_one_of_le₀ (h1.trans h2) (Real.exp_pos _).le
    have h4 : a / lam + 1 / lam ^ 2 ≤ 40 * (1 + 2 * (a - 5)) := by dsimp [lam]; linarith
    calc (a / lam + 1 / lam ^ 2) * Real.exp (-lam * (a - 5))
        ≤ (40 * (1 + 2 * (a - 5))) * Real.exp (-lam * (a - 5)) := by gcongr
      _ = 40 * ((1 + 2 * (a - 5)) * Real.exp (-lam * (a - 5))) := by ring
      _ ≤ 40 * 1 := by gcongr
      _ = 40 := by ring
  calc F b - F a ≤ -F a := by linarith
    _ = (1 / 40 : ℝ) * ((a / lam + 1 / lam ^ 2) * Real.exp (-lam * (a - 5))) := by dsimp [F]; ring
    _ ≤ (1 / 40 : ℝ) * 40 := by gcongr
    _ = 1 := by norm_num

private lemma full_moment_upper_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, t * (riPhiUpper (t - 1) - 1) ≤ 50 := by
  obtain ⟨hU_cont, _, _, _, _, _⟩ := riPhi_continuous_mono_and_range
  have hg_cont : ContinuousOn (fun t : ℝ ↦ t * (riPhiUpper (t - 1) - 1)) (Set.Icc a b) :=
    continuousOn_id.mul
      ((hU_cont.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ show (1 : ℝ) ≤ t - 1 by linarith [ht.1, ha]).sub continuousOn_const)
  have h_all_int := hg_cont.intervalIntegrable_of_Icc (μ := volume) hab
  by_cases ha5 : 5 ≤ a
  · have h_eq : ∫ t in a..b, t * (riPhiUpper (t - 1) - 1) =
        ∫ t in a..b, t * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5))) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hab] at ht
      have ht5 : 5 ≤ t := ha5.trans ht.1
      rcases eq_or_lt_of_le ht5 with h5 | hgt5
      · have ht1 : t - 1 = 4 := by linarith
        have h4 : riPhiUpper (t - 1) = 1 + 1 / 40 := by rw [ht1, riPhiUpper_at_four]
        rw [h4, ← h5]; norm_num
      · unfold riPhiUpper
        simp only [show ¬(t - 1 ≤ 3) by linarith, show ¬(t - 1 ≤ 4) by linarith, ↓reduceIte]
        congr 2; ring_nf
    rw [h_eq]
    exact (tail_moment_le_six ha5 hab).trans (by norm_num)
  · have ha_lt5 : a < 5 := lt_of_not_ge ha5
    set m := min b 5
    have ham : a ≤ m := le_min hab ha_lt5.le
    have hmb : m ≤ b := min_le_left b 5
    have hm5 : m ≤ 5 := min_le_right b 5
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ t * (riPhiUpper (t - 1) - 1)) volume a m :=
      h_all_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le hab]; exact ⟨ham, hmb⟩))
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ t * (riPhiUpper (t - 1) - 1)) volume m b :=
      h_all_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hab]; exact ⟨ham, hmb⟩) Set.right_mem_uIcc)
    have h_split := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have h1 : ∫ t in a..m, t * (riPhiUpper (t - 1) - 1) ≤ 45 := by
      have hconst : ∫ t in a..m, (15 : ℝ) = (m - a) * 15 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      have h_mono : ∫ t in a..m, t * (riPhiUpper (t - 1) - 1) ≤ ∫ t in a..m, (15 : ℝ) := by
        refine intervalIntegral.integral_mono_on ham hi1
          (_root_.intervalIntegrable_const (c := (15 : ℝ)) (μ := volume)) fun t ht ↦ ?_
        have ht1 : 1 ≤ t - 1 := by linarith [ht.1, ha]
        have ht5 : t ≤ 5 := ht.2.trans hm5
        have ht0 : 0 ≤ t := by linarith
        have hu := riPhiUpper_sub_one_le_three ht1
        nlinarith
      rw [hconst] at h_mono
      linarith
    have h2 : ∫ t in m..b, t * (riPhiUpper (t - 1) - 1) ≤ 1 := by
      dsimp only [m]
      rcases le_or_gt b 5 with hb5 | hb5
      · rw [min_eq_left hb5, intervalIntegral.integral_same]; norm_num
      · rw [min_eq_right hb5.le]
        have h_eq : ∫ t in (5 : ℝ)..b, t * (riPhiUpper (t - 1) - 1) =
            ∫ t in (5 : ℝ)..b, t * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5))) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le hb5.le] at ht
          rcases eq_or_lt_of_le ht.1 with h5 | hgt5
          · have ht1 : t - 1 = 4 := by linarith
            have h4 : riPhiUpper (t - 1) = 1 + 1 / 40 := by rw [ht1, riPhiUpper_at_four]
            rw [h4, ← h5]; norm_num
          · unfold riPhiUpper
            simp only [show ¬(t - 1 ≤ 3) by linarith, show ¬(t - 1 ≤ 4) by linarith, ↓reduceIte]
            congr 2; ring_nf
        rw [h_eq]
        exact tail_moment_le_six le_rfl hb5.le
    linarith

private lemma full_moment_lower_le {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, t * (1 - riPhiLower (t - 1)) ≤ 25 := by
  obtain ⟨_, _, _, hL_cont, _, _⟩ := riPhi_continuous_mono_and_range
  have hg_cont : ContinuousOn (fun t : ℝ ↦ t * (1 - riPhiLower (t - 1))) (Set.Icc a b) :=
    continuousOn_id.mul (continuousOn_const.sub
      (hL_cont.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ show (2 : ℝ) ≤ t - 1 by linarith [ht.1, ha]))
  have h_all_int := hg_cont.intervalIntegrable_of_Icc (μ := volume) hab
  by_cases ha5 : 5 ≤ a
  · have h_eq : ∫ t in a..b, t * (1 - riPhiLower (t - 1)) =
        ∫ t in a..b, t * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5))) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hab] at ht
      have ht5 : 5 ≤ t := ha5.trans ht.1
      rcases eq_or_lt_of_le ht5 with h5 | hgt5
      · have ht1 : t - 1 = 4 := by linarith
        have h4 : riPhiLower (t - 1) = 1 - 1 / 40 := by rw [ht1, riPhiLower_at_four]
        rw [h4, ← h5]; norm_num
      · unfold riPhiLower
        simp only [show ¬(t - 1 ≤ 4) by linarith, ↓reduceIte]
        congr 2; ring_nf
    rw [h_eq]
    exact (tail_moment_le_six ha5 hab).trans (by norm_num)
  · have ha_lt5 : a < 5 := lt_of_not_ge ha5
    set m := min b 5
    have ham : a ≤ m := le_min hab ha_lt5.le
    have hmb : m ≤ b := min_le_left b 5
    have hm5 : m ≤ 5 := min_le_right b 5
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ t * (1 - riPhiLower (t - 1))) volume a m :=
      h_all_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le hab]; exact ⟨ham, hmb⟩))
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ t * (1 - riPhiLower (t - 1))) volume m b :=
      h_all_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hab]; exact ⟨ham, hmb⟩) Set.right_mem_uIcc)
    have h_split := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have h1 : ∫ t in a..m, t * (1 - riPhiLower (t - 1)) ≤ 20 := by
      have hconst : ∫ t in a..m, (10 : ℝ) = (m - a) * 10 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      have h_mono : ∫ t in a..m, t * (1 - riPhiLower (t - 1)) ≤ ∫ t in a..m, (10 : ℝ) := by
        refine intervalIntegral.integral_mono_on ham hi1
          (_root_.intervalIntegrable_const (c := (10 : ℝ)) (μ := volume)) fun t ht ↦ ?_
        have ht2 : 2 ≤ t - 1 := by linarith [ht.1, ha]
        have ht5 : t ≤ 5 := ht.2.trans hm5
        have ht0 : 0 ≤ t := by linarith
        have hl := one_sub_riPhiLower_le_two ht2
        nlinarith
      rw [hconst] at h_mono
      linarith
    have h2 : ∫ t in m..b, t * (1 - riPhiLower (t - 1)) ≤ 1 := by
      dsimp only [m]
      rcases le_or_gt b 5 with hb5 | hb5
      · rw [min_eq_left hb5, intervalIntegral.integral_same]; norm_num
      · rw [min_eq_right hb5.le]
        have h_eq : ∫ t in (5 : ℝ)..b, t * (1 - riPhiLower (t - 1)) =
            ∫ t in (5 : ℝ)..b, t * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5))) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le hb5.le] at ht
          rcases eq_or_lt_of_le ht.1 with h5 | hgt5
          · have ht1 : t - 1 = 4 := by linarith
            have h4 : riPhiLower (t - 1) = 1 - 1 / 40 := by rw [ht1, riPhiLower_at_four]
            rw [h4, ← h5]; norm_num
          · unfold riPhiLower
            simp only [show ¬(t - 1 ≤ 4) by linarith, ↓reduceIte]
            congr 2; ring_nf
        rw [h_eq]
        exact tail_moment_le_six le_rfl hb5.le
    linarith

private lemma log_floor_rpow_bounds {x : ℝ} (hx : 16 ≤ x) :
    Real.log x - 1 / (⌊x⌋₊ : ℝ) ≤ Real.log (⌊x⌋₊ : ℝ) ∧ Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := by
  have hx_pos : 0 < x := by linarith
  have hfl_ge : (16 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
    have h : 16 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    exact_mod_cast h
  have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by linarith
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  constructor
  · have h_log_le : Real.log x - Real.log (⌊x⌋₊ : ℝ) ≤ 1 / (⌊x⌋₊ : ℝ) := by
      rw [← Real.log_div hx_pos.ne' hfl_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hx_pos hfl_pos)
      have h2 : x / (⌊x⌋₊ : ℝ) - 1 ≤ 1 / (⌊x⌋₊ : ℝ) := by
        rw [div_sub_one hfl_pos.ne']
        exact div_le_div_of_nonneg_right (by linarith) hfl_pos.le
      linarith
    linarith
  · exact Real.log_le_log hfl_pos hfl_le

private lemma mertens_window_lower
    {C₃ : ℝ} (hC₃_ge1 : 1 ≤ C₃)
    (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
          mertensProd w / mertensProd z ∧
        mertensProd w / mertensProd z ≤
          (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    {z : ℕ} {D a b : ℝ}
    (ha : 1 ≤ a) (hab : a + 1 ≤ b) (hb : b ≤ 12)
    (hz_log : 1000 * C₃ ≤ Real.log (z : ℝ))
    (hs_ge1 : (z : ℝ) ≤ D) (hs_lt_b : (D ^ (1 / a) : ℝ) ≤ (z : ℝ)) :
    let w₁ := ⌊D ^ (1 / b)⌋₊
    let w₂ := ⌊D ^ (1 / a)⌋₊
    2 ≤ w₁ ∧ w₁ ≤ w₂ ∧ w₂ ≤ z ∧
      1 / (2 * (Real.log D / Real.log (z : ℝ))) ≤
        ∑ p ∈ w₂.primesBelow \ w₁.primesBelow,
          mertensProd p / ((p : ℝ) * mertensProd z) := by
  intro w₁ w₂
  have hz_gt1 : 1 < z := by
    have hlog2 : Real.log (2 : ℝ) < Real.log (z : ℝ) := by
      have := Real.log_two_lt_d9; linarith
    have hz_ne0 : z ≠ 0 := by
      rintro rfl; simp at hz_log; linarith
    have hz_pos0 : (0 : ℝ) < (z : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz_ne0
    have h2z : (2 : ℝ) < (z : ℝ) := (Real.log_lt_log_iff (by norm_num) hz_pos0).mp hlog2
    have h2_nat : 2 ≤ z := Nat.cast_lt.mp h2z |>.le
    omega
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith
  have hD_ge_z : (z : ℝ) ≤ D := hs_ge1
  have hD_gt1 : 1 < D := lt_of_lt_of_le (by exact_mod_cast hz_gt1) hD_ge_z
  have hD_pos : 0 < D := by linarith
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  have hlogz_le_D : Real.log (z : ℝ) ≤ Real.log D := Real.log_le_log hz_pos hD_ge_z
  have h_log_pow_b : 80 * C₃ ≤ Real.log (D ^ (1 / b)) := by
    have hb_pos : 0 < b := by linarith
    rw [Real.log_rpow hD_pos, one_div, inv_mul_eq_div]
    calc 80 * C₃ ≤ Real.log (z : ℝ) / 12 := by linarith
      _ ≤ Real.log D / 12 := div_le_div_of_nonneg_right hlogz_le_D (by norm_num)
      _ ≤ Real.log D / b := div_le_div_of_nonneg_left hlogD_pos.le hb_pos hb
  have h_pow_b : 16 ≤ D ^ (1 / b) := by
    have h16 : Real.log (16 : ℝ) ≤ 80 * C₃ := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)
      linarith
    have hlog_pos : Real.log (16 : ℝ) ≤ Real.log (D ^ (1 / b)) := h16.trans h_log_pow_b
    exact (Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hD_pos _)).mp hlog_pos
  have h_b_le_a : D ^ (1 / b) ≤ D ^ (1 / a) :=
    Real.rpow_le_rpow_of_exponent_le hD_gt1.le (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hw₁_ge16 : 16 ≤ w₁ := Nat.le_floor h_pow_b
  have hw₁_ge2 : 2 ≤ w₁ := by omega
  have hw₁_le_w₂ : w₁ ≤ w₂ := Nat.floor_mono h_b_le_a
  have hw₂_le_z : w₂ ≤ z := Nat.floor_le_of_le hs_lt_b
  refine ⟨hw₁_ge2, hw₁_le_w₂, hw₂_le_z, ?_⟩
  have h_tel :
      ∑ p ∈ w₂.primesBelow \ w₁.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z) =
        mertensProd w₁ / mertensProd z - mertensProd w₂ / mertensProd z := by
    have ht := mertensProd_telescoping hw₁_le_w₂
    have hVz_pos := mertensProd_pos z
    have h1 :
        ∑ p ∈ w₂.primesBelow \ w₁.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z) =
          (∑ p ∈ w₂.primesBelow \ w₁.primesBelow, (1 / (p : ℝ)) * mertensProd p) /
            mertensProd z := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) :=
        by exact_mod_cast (Nat.mem_primesBelow.mp (Finset.sdiff_subset hp)).2.pos
      field_simp [hp_pos.ne', hVz_pos.ne']
    rw [h1, show ∑ p ∈ w₂.primesBelow \ w₁.primesBelow, (1 / (p : ℝ)) * mertensProd p =
        mertensProd w₁ - mertensProd w₂ by linarith, sub_div]
  rw [h_tel]
  have hr1 := (hC₃ w₁ z hw₁_ge2 (hw₁_le_w₂.trans hw₂_le_z)).1
  have hr2 := (hC₃ w₂ z (hw₁_ge2.trans hw₁_le_w₂) hw₂_le_z).2
  have hw₁_pos : (0 : ℝ) < (w₁ : ℝ) := by exact_mod_cast (by omega : 0 < w₁)
  have hw₂_pos : (0 : ℝ) < (w₂ : ℝ) := by exact_mod_cast (by omega : 0 < w₂)
  have hlog_w₁_bounds := log_floor_rpow_bounds h_pow_b
  have hlog_w₂_bounds := log_floor_rpow_bounds (h_pow_b.trans h_b_le_a)
  have hlogw₁_ge : 80 * C₃ - 1 / 16 ≤ Real.log (w₁ : ℝ) := by
    have h1 : (16 : ℝ) ≤ (w₁ : ℝ) := by exact_mod_cast hw₁_ge16
    have h2 : 1 / (w₁ : ℝ) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) h1
    linarith [h_log_pow_b, hlog_w₁_bounds.1]
  have hlogw₁_ge_79 : 79 * C₃ ≤ Real.log (w₁ : ℝ) := by linarith
  have hlogw₁_pos : 0 < Real.log (w₁ : ℝ) := by linarith
  have hlogw₁_le_w₂ : Real.log (w₁ : ℝ) ≤ Real.log (w₂ : ℝ) :=
    Real.log_le_log hw₁_pos (by exact_mod_cast hw₁_le_w₂)
  have hlogw₂_pos : 0 < Real.log (w₂ : ℝ) := by linarith
  have hs_pos : 0 < Real.log D / Real.log (z : ℝ) := div_pos hlogD_pos hlogz_pos
  have h_r1_lb : b / (Real.log D / Real.log (z : ℝ)) ≤ Real.log (z : ℝ) / Real.log (w₁ : ℝ) := by
    have hw₁_ub : Real.log (w₁ : ℝ) ≤ Real.log D / b := by
      calc Real.log (w₁ : ℝ) ≤ Real.log (D ^ (1 / b)) := hlog_w₁_bounds.2
        _ = Real.log D / b := by rw [Real.log_rpow hD_pos]; ring
    rw [div_div_eq_mul_div, mul_comm b, div_le_div_iff₀ hlogD_pos hlogw₁_pos]
    calc Real.log (z : ℝ) * b * Real.log (w₁ : ℝ)
        ≤ Real.log (z : ℝ) * b * (Real.log D / b) :=
          mul_le_mul_of_nonneg_left hw₁_ub (mul_nonneg hlogz_pos.le (by linarith))
      _ = Real.log (z : ℝ) * Real.log D := by field_simp [show b ≠ 0 by linarith]
  have h_r2_ub : Real.log (z : ℝ) / Real.log (w₂ : ℝ) ≤
      (100 / 99 : ℝ) * (a / (Real.log D / Real.log (z : ℝ))) := by
    have hw₂_lb : (99 / 100 : ℝ) * (Real.log D / a) ≤ Real.log (w₂ : ℝ) := by
      have hDa : 80 ≤ Real.log D / a := by
        calc 80 ≤ 80 * C₃ := by linarith
          _ ≤ Real.log (D ^ (1 / b)) := h_log_pow_b
          _ = Real.log D / b := by rw [Real.log_rpow hD_pos]; ring
          _ ≤ Real.log D / a := div_le_div_of_nonneg_left hlogD_pos.le (by positivity) (by linarith)
      have hw₂_16 : (16 : ℝ) ≤ (w₂ : ℝ) := by exact_mod_cast (hw₁_ge16.trans hw₁_le_w₂)
      have hinv : 1 / (w₂ : ℝ) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hw₂_16
      have hlogDa : Real.log (D ^ (1 / a)) = Real.log D / a := by
        rw [Real.log_rpow hD_pos]; ring
      linarith [hlog_w₂_bounds.1]
    rw [div_div_eq_mul_div, mul_comm a (Real.log (z : ℝ)), mul_div_assoc',
      div_le_div_iff₀ hlogw₂_pos hlogD_pos]
    calc Real.log (z : ℝ) * Real.log D
        = Real.log (z : ℝ) * a * (Real.log D / a) := by field_simp [show a ≠ 0 by linarith]
      _ = ((100 / 99 : ℝ) * (Real.log (z : ℝ) * a)) * ((99 / 100 : ℝ) * (Real.log D / a)) := by ring
      _ ≤ ((100 / 99 : ℝ) * (Real.log (z : ℝ) * a)) * Real.log (w₂ : ℝ) := by gcongr
  have h_f1_lb : (78 / 79 : ℝ) ≤ 1 - C₃ / Real.log (w₁ : ℝ) := by
    have h1 : C₃ / Real.log (w₁ : ℝ) ≤ 1 / 79 := by
      rw [div_le_div_iff₀ hlogw₁_pos (by norm_num)]; linarith
    linarith
  have h_f2_ub : 1 + C₃ / Real.log (w₂ : ℝ) ≤ (80 / 79 : ℝ) := by
    have h1 : C₃ / Real.log (w₂ : ℝ) ≤ 1 / 79 := by
      rw [div_le_div_iff₀ hlogw₂_pos (by norm_num)]; linarith
    linarith
  set s := Real.log D / Real.log (z : ℝ)
  have h1 : (b / s) * (78 / 79 : ℝ) ≤ (Real.log (z : ℝ) / Real.log (w₁ : ℝ)) * (1 - C₃ / Real.log (w₁ : ℝ)) :=
    mul_le_mul h_r1_lb h_f1_lb (by norm_num) (by positivity)
  have h2 : (Real.log (z : ℝ) / Real.log (w₂ : ℝ)) * (1 + C₃ / Real.log (w₂ : ℝ)) ≤
      ((100 / 99 : ℝ) * (a / s)) * (80 / 79 : ℝ) :=
    mul_le_mul h_r2_ub h_f2_ub (add_nonneg zero_le_one (div_nonneg (by linarith) hlogw₂_pos.le))
      (by positivity)
  have ha11 : a ≤ 11 := by linarith
  have h_num : (1 / 2 : ℝ) ≤ b * (78 / 79 : ℝ) - ((100 / 99 : ℝ) * a) * (80 / 79 : ℝ) := by
    nlinarith
  calc 1 / (2 * s) = (1 / 2 : ℝ) / s := by ring
    _ ≤ (b * (78 / 79 : ℝ) - ((100 / 99 : ℝ) * a) * (80 / 79 : ℝ)) / s :=
        div_le_div_of_nonneg_right h_num hs_pos.le
    _ = (b / s) * (78 / 79 : ℝ) - ((100 / 99 : ℝ) * (a / s)) * (80 / 79 : ℝ) := by ring
    _ ≤ mertensProd w₁ / mertensProd z - mertensProd w₂ / mertensProd z := by linarith

private lemma lemma3_finite_base (Z₀ : ℕ) (_hZ₀ : 2 ≤ Z₀) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ z : ℕ, 2 ≤ z → z < Z₀ → ∀ D : ℝ,
      ((z : ℝ) ≤ D → deltaPlus D z ≤ K₀ * (riPhiUpper (Real.log D / Real.log (z : ℝ)) - 1)) ∧
      ((z : ℝ) ^ 2 ≤ D → deltaMinus D z ≤ K₀ * (1 - riPhiLower (Real.log D / Real.log (z : ℝ)))) := by
  let P₀ := ∏ p ∈ Z₀.primesBelow, p
  have hP₀_prime : ∀ p ∈ Z₀.primesBelow, p.Prime := fun p hp ↦ (Nat.mem_primesBelow.mp hp).2
  have hP₀_pos : 0 < P₀ := Finset.prod_pos fun p hp ↦ (hP₀_prime p hp).pos
  have hP₀_ge1 : (1 : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast hP₀_pos
  have hV_min_pos : 0 < mertensProd Z₀ := mertensProd_pos Z₀
  have h_prod_mono : ∀ z : ℕ, z ≤ Z₀ → mertensProd Z₀ ≤ mertensProd z := by
    intro z hz
    have htel := mertensProd_telescoping hz
    have hnn : 0 ≤ ∑ p ∈ Z₀.primesBelow \ z.primesBelow, (1 / (p : ℝ)) * mertensProd p :=
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (by positivity) (mertensProd_pos p).le
    linarith
  let S_fin : ℝ := 4 * Real.log (P₀ : ℝ) / Real.log 2 + 4
  have hS_fin_ge4 : 4 ≤ S_fin := by
    have h1 : 0 ≤ Real.log (P₀ : ℝ) := Real.log_nonneg hP₀_ge1
    have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have h3 : 0 ≤ 4 * Real.log (P₀ : ℝ) / Real.log 2 := div_nonneg (mul_nonneg (by norm_num) h1) h2.le
    dsimp [S_fin]; linarith
  let e_fin : ℝ := (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (S_fin - 4))
  have he_fin_pos : 0 < e_fin := by positivity
  let K₀ : ℝ := max 1 (((P₀ + 1 : ℝ) / mertensProd Z₀) / e_fin)
  have hK₀_ge1 : 1 ≤ K₀ := le_max_left _ _
  refine ⟨K₀, hK₀_ge1, fun z hz2 hzZ₀ D ↦ ?_⟩
  have hVz_ge : mertensProd Z₀ ≤ mertensProd z := h_prod_mono z hzZ₀.le
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlog2_le : Real.log (2 : ℝ) ≤ Real.log (z : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hz2)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h_large_D : (P₀ : ℝ) ^ 4 < D →
      riMainUpper D z = mertensProd z ∧ riMainLower D z = mertensProd z := by
    intro hDP
    classical
    let Pz := ∏ p ∈ z.primesBelow, p
    have hPz_prime : ∀ p ∈ z.primesBelow, p.Prime := fun p hp ↦ (Nat.mem_primesBelow.mp hp).2
    have hPz_pos : 0 < Pz := Finset.prod_pos fun p hp ↦ (hPz_prime p hp).pos
    have hPz_dvd : Pz ∣ P₀ := Finset.prod_dvd_prod_of_subset _ _ id (Nat.primesBelow_mono hzZ₀.le)
    have hPz_le : (Pz : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast Nat.le_of_dvd hP₀_pos hPz_dvd
    have hPz_pow4 : (Pz : ℝ) ^ 4 < D := by
      have hPz_nn : (0 : ℝ) ≤ (Pz : ℝ) := Nat.cast_nonneg Pz
      have h1 : (Pz : ℝ) ^ 4 ≤ (P₀ : ℝ) ^ 4 := pow_le_pow_left₀ hPz_nn hPz_le 4
      linarith
    have hPz_lt_D : (Pz : ℝ) < D := by
      have h1 : (1 : ℝ) ≤ (Pz : ℝ) := by exact_mod_cast hPz_pos
      have h2 : (Pz : ℝ) ≤ (Pz : ℝ) ^ 4 := le_self_pow₀ h1 (by norm_num)
      linarith
    have h_cond_all : ∀ d : ℕ, d ∈ Pz.divisors →
        (d ∈ riUpperSet D z ∧ d ∈ riLowerSet D z) := by
      intro d hd
      have hd_dvd : d ∣ Pz := (Nat.mem_divisors.mp hd).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hPz_pos
      have hd_le_Pz : d ≤ Pz := Nat.le_of_dvd hPz_pos hd_dvd
      have hd_le_D : d ≤ ⌊D⌋₊ := Nat.le_floor (le_trans (by exact_mod_cast hd_le_Pz) hPz_lt_D.le)
      have hPz_sq : Squarefree Pz := by
        have h := Nat.squarefree_prod_primeFactors Pz
        rwa [Nat.primeFactors_prod hPz_prime] at h
      have hd_sq : Squarefree d := hPz_sq.squarefree_of_dvd hd_dvd
      have hd_pf : ∀ p ∈ d.primeFactors, p < z := by
        intro p hp
        have hp_dvd : p ∣ Pz := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd_dvd
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hmem : p ∈ z.primesBelow := by
          rw [← Nat.primeFactors_prod hPz_prime, Nat.mem_primeFactors]
          exact ⟨hp_prime, hp_dvd, hPz_pos.ne'⟩
        exact (Nat.mem_primesBelow.mp hmem).1
      have h_prod_eq : (riDescPrimes d).prod = d := by
        rw [← Multiset.prod_coe, riDescPrimes, Finset.sort_eq]
        have h := Nat.prod_primeFactors_of_squarefree hd_sq
        rwa [Finset.prod_eq_multiset_prod, Multiset.map_id'] at h
      have h_list_bound : ∀ i : ℕ, (hi : i < (riDescPrimes d).length) →
          ((((riDescPrimes d).take i).prod : ℕ) : ℝ) * (((riDescPrimes d)[i]'hi : ℕ) : ℝ) ^ 3 < D := by
        intro i hi
        have h_prod_dvd : ((riDescPrimes d).take i).prod ∣ d := by
          conv_rhs => rw [← h_prod_eq, ← List.prod_take_mul_prod_drop (riDescPrimes d) i]
          exact dvd_mul_right _ _
        have h_take_le : ((riDescPrimes d).take i).prod ≤ Pz :=
          (Nat.le_of_dvd hd_pos h_prod_dvd).trans hd_le_Pz
        have h_elem_dvd : (riDescPrimes d)[i]'hi ∣ d := by
          have hmem : (riDescPrimes d)[i]'hi ∈ d.primeFactors.sort (fun x1 x2 ↦ x2 ≤ x1) :=
            List.getElem_mem hi
          rw [Finset.mem_sort] at hmem
          exact Nat.dvd_of_mem_primeFactors hmem
        have h_elem_le : (riDescPrimes d)[i]'hi ≤ Pz :=
          (Nat.le_of_dvd hd_pos h_elem_dvd).trans hd_le_Pz
        have h_real1 : ((((riDescPrimes d).take i).prod : ℕ) : ℝ) ≤ (Pz : ℝ) := by exact_mod_cast h_take_le
        have h_real2 : (((riDescPrimes d)[i]'hi : ℕ) : ℝ) ≤ (Pz : ℝ) := by exact_mod_cast h_elem_le
        calc ((((riDescPrimes d).take i).prod : ℕ) : ℝ) * (((riDescPrimes d)[i]'hi : ℕ) : ℝ) ^ 3
            ≤ (Pz : ℝ) * (Pz : ℝ) ^ 3 := by gcongr
          _ = (Pz : ℝ) ^ 4 := by ring
          _ < D := hPz_pow4
      have hmem_Icc : d ∈ Finset.Icc 1 ⌊D⌋₊ := Finset.mem_Icc.mpr ⟨hd_pos, hd_le_D⟩
      refine ⟨?_, ?_⟩
      · unfold riUpperSet
        rw [Finset.mem_filter]
        exact ⟨hmem_Icc, hd_sq, hd_pf, fun i hi _ ↦ h_list_bound i hi⟩
      · unfold riLowerSet
        rw [Finset.mem_filter]
        exact ⟨hmem_Icc, hd_sq, hd_pf, fun i hi _ ↦ h_list_bound i hi⟩
    have h_sub_up : riUpperSet D z = Pz.divisors := by
      ext d
      constructor
      · intro hd
        simp only [riUpperSet, Finset.mem_filter, Finset.mem_Icc] at hd
        have hd_dvd : d ∣ Pz := by
          rw [← Nat.prod_primeFactors_of_squarefree hd.2.1]
          exact Finset.prod_dvd_prod_of_subset _ _ id fun p hp ↦
            Nat.mem_primesBelow.mpr ⟨hd.2.2.1 p hp, Nat.prime_of_mem_primeFactors hp⟩
        exact Nat.mem_divisors.mpr ⟨hd_dvd, hPz_pos.ne'⟩
      · intro hd; exact (h_cond_all d hd).1
    have h_sub_low : riLowerSet D z = Pz.divisors := by
      ext d
      constructor
      · intro hd
        simp only [riLowerSet, Finset.mem_filter, Finset.mem_Icc] at hd
        have hd_dvd : d ∣ Pz := by
          rw [← Nat.prod_primeFactors_of_squarefree hd.2.1]
          exact Finset.prod_dvd_prod_of_subset _ _ id fun p hp ↦
            Nat.mem_primesBelow.mpr ⟨hd.2.2.1 p hp, Nat.prime_of_mem_primeFactors hp⟩
        exact Nat.mem_divisors.mpr ⟨hd_dvd, hPz_pos.ne'⟩
      · intro hd; exact (h_cond_all d hd).2
    have hsum := sum_divisors_moebius_div z.primesBelow hPz_prime
    unfold riMainUpper riMainLower mertensProd
    rw [h_sub_up, h_sub_low, hsum]
    exact ⟨rfl, rfl⟩
  have h_abs_sum_le : ∀ S : Finset ℕ, S ⊆ P₀.divisors →
      |∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)| ≤ (P₀ : ℝ) := by
    intro S hS
    calc |∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)|
        ≤ ∑ d ∈ S, |(ArithmeticFunction.moebius d : ℝ) / (d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ S, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors (hS hd)
          have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
          have h_abs_mu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            by_cases hsq : Squarefree d
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow,
                Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, abs_zero]
              norm_num
          rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (d : ℝ))]
          exact div_le_one_of_le₀ (h_abs_mu.trans hd_ge1) (by linarith)
      _ = (S.card : ℝ) := by simp
      _ ≤ (P₀.divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card hS
      _ ≤ (P₀ : ℝ) := by exact_mod_cast Nat.card_divisors_le_self P₀
  have h_up_sub : ∀ (hD : (z : ℝ) ≤ D) (hDP : D ≤ (P₀ : ℝ) ^ 4),
      deltaPlus D z ≤ (P₀ + 1 : ℝ) / mertensProd Z₀ := by
    intro hD hDP
    have hsub : riUpperSet D z ⊆ P₀.divisors := by
      intro d hd
      simp only [riUpperSet, Finset.mem_filter, Finset.mem_Icc] at hd
      have hd_dvd : d ∣ P₀ := by
        rw [← Nat.prod_primeFactors_of_squarefree hd.2.1]
        exact Finset.prod_dvd_prod_of_subset _ _ id fun p hp ↦
          Nat.mem_primesBelow.mpr ⟨lt_of_lt_of_le (hd.2.2.1 p hp) hzZ₀.le,
            Nat.prime_of_mem_primeFactors hp⟩
      exact Nat.mem_divisors.mpr ⟨hd_dvd, hP₀_pos.ne'⟩
    have h1 := (abs_le.mp (h_abs_sum_le _ hsub)).2
    have hVz_le1 : mertensProd z ≤ 1 := by
      have := mertensProd_telescoping hz2
      have hnn : 0 ≤ ∑ p ∈ z.primesBelow \ (2 : ℕ).primesBelow, (1 / (p : ℝ)) * mertensProd p :=
        Finset.sum_nonneg fun p _ ↦ mul_nonneg (by positivity) (mertensProd_pos p).le
      linarith [mertensProd_two]
    have h_num : riMainUpper D z - mertensProd z ≤ (P₀ + 1 : ℝ) := by
      change ∑ d ∈ riUpperSet D z, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) - mertensProd z ≤ _
      linarith [(mertensProd_pos z).le]
    unfold deltaPlus
    exact div_le_div₀ (by positivity) h_num hV_min_pos hVz_ge
  have h_low_sub : ∀ (hD : (z : ℝ) ^ 2 ≤ D) (hDP : D ≤ (P₀ : ℝ) ^ 4),
      deltaMinus D z ≤ (P₀ + 1 : ℝ) / mertensProd Z₀ := by
    intro hD hDP
    have hsub : riLowerSet D z ⊆ P₀.divisors := by
      intro d hd
      simp only [riLowerSet, Finset.mem_filter, Finset.mem_Icc] at hd
      have hd_dvd : d ∣ P₀ := by
        rw [← Nat.prod_primeFactors_of_squarefree hd.2.1]
        exact Finset.prod_dvd_prod_of_subset _ _ id fun p hp ↦
          Nat.mem_primesBelow.mpr ⟨lt_of_lt_of_le (hd.2.2.1 p hp) hzZ₀.le,
            Nat.prime_of_mem_primeFactors hp⟩
      exact Nat.mem_divisors.mpr ⟨hd_dvd, hP₀_pos.ne'⟩
    have h1 := (abs_le.mp (h_abs_sum_le _ hsub)).1
    have hVz_le1 : mertensProd z ≤ 1 := by
      have := mertensProd_telescoping hz2
      have hnn : 0 ≤ ∑ p ∈ z.primesBelow \ (2 : ℕ).primesBelow, (1 / (p : ℝ)) * mertensProd p :=
        Finset.sum_nonneg fun p _ ↦ mul_nonneg (by positivity) (mertensProd_pos p).le
      linarith [mertensProd_two]
    have h_num : mertensProd z - riMainLower D z ≤ (P₀ + 1 : ℝ) := by
      change mertensProd z - ∑ d ∈ riLowerSet D z, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ≤ _
      linarith
    unfold deltaMinus
    exact div_le_div₀ (by positivity) h_num hV_min_pos hVz_ge
  have h_s_le : D ≤ (P₀ : ℝ) ^ 4 → 1 ≤ D → Real.log D / Real.log (z : ℝ) ≤ S_fin := by
    intro hDP hD1
    have hD_pos : 0 < D := by linarith
    have hlog_le : Real.log D ≤ 4 * Real.log (P₀ : ℝ) := by
      calc Real.log D ≤ Real.log ((P₀ : ℝ) ^ 4) := Real.log_le_log hD_pos hDP
        _ = 4 * Real.log (P₀ : ℝ) := Real.log_pow _ 4
    have h1 : Real.log D / Real.log (z : ℝ) ≤ 4 * Real.log (P₀ : ℝ) / Real.log 2 :=
      div_le_div₀ (by positivity) hlog_le hlog2_pos hlog2_le
    dsimp [S_fin]; linarith
  have h_barrier_lb_u : ∀ s : ℝ, 1 ≤ s → s ≤ S_fin → e_fin ≤ riPhiUpper s - 1 := by
    intro s hs1 hs_le
    obtain ⟨_, hU_anti, _, _, _, _⟩ := riPhi_continuous_mono_and_range
    have h1 := hU_anti hs1 (by linarith : (1 : ℝ) ≤ S_fin) hs_le
    have hS : riPhiUpper S_fin - 1 = e_fin := by
      by_cases h4 : S_fin = 4
      · rw [h4, riPhiUpper_at_four]; dsimp [e_fin]; rw [h4]; simp
      · have hgt : 4 < S_fin := lt_of_le_of_ne hS_fin_ge4 (Ne.symm h4)
        unfold riPhiUpper
        simp only [show ¬(S_fin ≤ 3) by linarith, show ¬(S_fin ≤ 4) by linarith, ↓reduceIte]
        dsimp [e_fin]; ring
    linarith
  have h_barrier_lb_l : ∀ s : ℝ, 2 ≤ s → s ≤ S_fin → e_fin ≤ 1 - riPhiLower s := by
    intro s hs2 hs_le
    obtain ⟨_, _, _, _, hL_mono, _⟩ := riPhi_continuous_mono_and_range
    have h1 := hL_mono hs2 (by linarith : (2 : ℝ) ≤ S_fin) hs_le
    have hS : 1 - riPhiLower S_fin = e_fin := by
      by_cases h4 : S_fin = 4
      · rw [h4, riPhiLower_at_four]; dsimp [e_fin]; rw [h4]; simp
      · have hgt : 4 < S_fin := lt_of_le_of_ne hS_fin_ge4 (Ne.symm h4)
        unfold riPhiLower
        simp only [show ¬(S_fin ≤ 4) by linarith, ↓reduceIte]
        dsimp [e_fin]; ring
    linarith
  constructor
  · intro hzD
    by_cases hDP : (P₀ : ℝ) ^ 4 < D
    · have heq := (h_large_D hDP).1
      have h0 : deltaPlus D z = 0 := by simp [deltaPlus, heq]
      rw [h0]
      have hs1 : 1 ≤ Real.log D / Real.log (z : ℝ) :=
        (one_le_div hlogz_pos).mpr (Real.log_le_log hz_pos hzD)
      exact mul_nonneg (by positivity) (riPhiUpper_sub_one_pos hs1).le
    · have hDP' : D ≤ (P₀ : ℝ) ^ 4 := le_of_not_gt hDP
      have hD1 : 1 ≤ D := le_trans (by exact_mod_cast (by omega : 1 ≤ z)) hzD
      have hs1 : 1 ≤ Real.log D / Real.log (z : ℝ) :=
        (one_le_div hlogz_pos).mpr (Real.log_le_log hz_pos hzD)
      have hs_le := h_s_le hDP' hD1
      have hb := h_barrier_lb_u (Real.log D / Real.log (z : ℝ)) hs1 hs_le
      have hu := h_up_sub hzD hDP'
      have hK_ge : ((P₀ + 1 : ℝ) / mertensProd Z₀) / e_fin ≤ K₀ := le_max_right _ _
      calc deltaPlus D z ≤ (P₀ + 1 : ℝ) / mertensProd Z₀ := hu
        _ = (((P₀ + 1 : ℝ) / mertensProd Z₀) / e_fin) * e_fin := by field_simp [he_fin_pos.ne']
        _ ≤ K₀ * (riPhiUpper (Real.log D / Real.log (z : ℝ)) - 1) := by gcongr
  · intro hz2D
    by_cases hDP : (P₀ : ℝ) ^ 4 < D
    · have heq := (h_large_D hDP).2
      have h0 : deltaMinus D z = 0 := by simp [deltaMinus, heq]
      rw [h0]
      have hs2 : 2 ≤ Real.log D / Real.log (z : ℝ) := by
        rw [le_div_iff₀ hlogz_pos]
        calc 2 * Real.log (z : ℝ) = Real.log ((z : ℝ) ^ 2) := by rw [Real.log_pow]; ring
          _ ≤ Real.log D := Real.log_le_log (by positivity) hz2D
      exact mul_nonneg (by positivity) (one_sub_riPhiLower_pos hs2).le
    · have hDP' : D ≤ (P₀ : ℝ) ^ 4 := le_of_not_gt hDP
      have hz_sq_ge1 : 1 ≤ z ^ 2 := Nat.one_le_pow 2 z (by omega)
      have hD1 : 1 ≤ D := le_trans (by exact_mod_cast hz_sq_ge1) hz2D
      have hzD : (z : ℝ) ≤ D := by
        have h1 : (z : ℝ) ≤ (z : ℝ) ^ 2 := le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ z)) (by norm_num)
        linarith
      have hs2 : 2 ≤ Real.log D / Real.log (z : ℝ) := by
        rw [le_div_iff₀ hlogz_pos]
        calc 2 * Real.log (z : ℝ) = Real.log ((z : ℝ) ^ 2) := by rw [Real.log_pow]; ring
          _ ≤ Real.log D := Real.log_le_log (by positivity) hz2D
      have hs_le := h_s_le hDP' hD1
      have hb := h_barrier_lb_l (Real.log D / Real.log (z : ℝ)) hs2 hs_le
      have hl := h_low_sub hz2D hDP'
      have hK_ge : ((P₀ + 1 : ℝ) / mertensProd Z₀) / e_fin ≤ K₀ := le_max_right _ _
      calc deltaMinus D z ≤ (P₀ + 1 : ℝ) / mertensProd Z₀ := hl
        _ = (((P₀ + 1 : ℝ) / mertensProd Z₀) / e_fin) * e_fin := by field_simp [he_fin_pos.ne']
        _ ≤ K₀ * (1 - riPhiLower (Real.log D / Real.log (z : ℝ))) := by gcongr

private lemma riPhiUpper_sub_one_eq_of_four_le {s : ℝ} (hs : 4 ≤ s) :
    riPhiUpper s - 1 = (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 4)) := by
  rcases eq_or_lt_of_le hs with rfl | h4
  · rw [riPhiUpper_at_four]; norm_num
  · unfold riPhiUpper
    simp only [show ¬(s ≤ 3) by linarith, show ¬(s ≤ 4) by linarith, ↓reduceIte]
    ring_nf

private lemma one_sub_riPhiLower_eq_of_four_le {s : ℝ} (hs : 4 ≤ s) :
    1 - riPhiLower s = (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 4)) := by
  rcases eq_or_lt_of_le hs with rfl | h4
  · rw [riPhiLower_at_four]; norm_num
  · unfold riPhiLower
    simp only [show ¬(s ≤ 4) by linarith, ↓reduceIte]
    ring_nf

private lemma exp_23_div_10_lt : Real.exp (23 / 10 : ℝ) < (11 : ℝ) := by
  have he1 : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h310 : Real.exp (3 / 10 : ℝ) ≤ (10 / 7 : ℝ) := by
    have h1 : (7 / 10 : ℝ) ≤ Real.exp (-(3 / 10 : ℝ)) := by
      have h' := Real.add_one_le_exp (-(3 / 10 : ℝ))
      linarith
    have h2 : Real.exp (3 / 10 : ℝ) = (Real.exp (-(3 / 10 : ℝ)))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [h2]
    calc (Real.exp (-(3 / 10 : ℝ)))⁻¹ ≤ (7 / 10 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) h1
      _ = 10 / 7 := by norm_num
  have h_split : Real.exp (23 / 10 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp (3 / 10 : ℝ) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
  rw [h_split]
  have he1_nn : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h310_nn : (0 : ℝ) ≤ Real.exp (3 / 10 : ℝ) := (Real.exp_pos _).le
  calc Real.exp 1 * Real.exp 1 * Real.exp (3 / 10 : ℝ)
      ≤ (2.72 : ℝ) * 2.72 * (10 / 7) := by gcongr
    _ < 11 := by norm_num

private noncomputable def wDamp (B : ℝ) (z : ℕ) : ℝ := 1 - B / Real.log (z : ℝ)

private lemma wDamp_mono_prime {B : ℝ} (hB : 0 ≤ B) {p z : ℕ} (hp : 2 ≤ p) (hpz : p < z) :
    wDamp B p ≤ wDamp B z := by
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlogp_le : Real.log (p : ℝ) ≤ Real.log (z : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hpz.le)
  have hdiv : B / Real.log (z : ℝ) ≤ B / Real.log (p : ℝ) :=
    div_le_div_of_nonneg_left hB hlogp_pos hlogp_le
  dsimp [wDamp]; linarith

private lemma wDamp_le_one {B : ℝ} (hB : 0 ≤ B) {z : ℕ} (hz : 2 ≤ z) :
    wDamp B z ≤ 1 := by
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have : 0 ≤ B / Real.log (z : ℝ) := div_nonneg hB hlogz_pos.le
  dsimp [wDamp]; linarith

private lemma lemma3_tail_s_ge10
    {C₃ B K : ℝ} (_hC₃_ge1 : 1 ≤ C₃)
    (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hB : 0 ≤ B) (hK : 0 ≤ K)
    {z : ℕ} (hz_log17 : 17 * max (15 * B) (1000 * C₃) ≤ Real.log (z : ℝ))
    (ih : ∀ w : ℕ, 2 ≤ w → max (15 * B) (1000 * C₃) ≤ Real.log (w : ℝ) → w < z → ∀ D : ℝ,
      ((w : ℝ) ≤ D → deltaPlus D w ≤ K * wDamp B w * (riPhiUpper (Real.log D / Real.log (w : ℝ)) - 1)) ∧
      ((w : ℝ) ^ 2 ≤ D → deltaMinus D w ≤ K * wDamp B w * (1 - riPhiLower (Real.log D / Real.log (w : ℝ)))))
    {D : ℝ} (hzD : (z : ℝ) ≤ D) (hs10 : 10 ≤ Real.log D / Real.log (z : ℝ)) :
    deltaPlus D z ≤ K * wDamp B z * (riPhiUpper (Real.log D / Real.log (z : ℝ)) - 1) ∧
    deltaMinus D z ≤ K * wDamp B z * (1 - riPhiLower (Real.log D / Real.log (z : ℝ))) := by
  have hB_nn0 : 0 ≤ max (15 * B) (1000 * C₃) := le_max_of_le_left (by linarith)
  have hz_log : max (15 * B) (1000 * C₃) ≤ Real.log (z : ℝ) := by linarith
  have hz_log1 : 1000 * C₃ ≤ Real.log (z : ℝ) := (le_max_right _ _).trans hz_log
  have hz_log2 : 15 * B ≤ Real.log (z : ℝ) := (le_max_left _ _).trans hz_log
  have hz_gt1 : 1 < z := by
    by_contra h
    have hz1 : z ≤ 1 := Nat.le_of_not_lt h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz1 with rfl | rfl
    · simp only [Nat.cast_zero, Real.log_zero] at hz_log1; linarith
    · simp only [Nat.cast_one, Real.log_one] at hz_log1; linarith
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith
  have hD_pos : 0 < D := lt_of_lt_of_le hz_pos hzD
  have hD_gt1 : 1 < D := lt_of_lt_of_le (by exact_mod_cast hz_gt1) hzD
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  have hlogD_ge : 10 * Real.log (z : ℝ) ≤ Real.log D := (le_div_iff₀ hlogz_pos).mp hs10
  have h_wDamp_nn : 0 ≤ wDamp B z := by
    have h1 : B / Real.log (z : ℝ) ≤ 1 / 15 := by
      rw [div_le_div_iff₀ hlogz_pos (by norm_num)]; linarith
    dsimp [wDamp]; linarith
  have hz_ge_1000 : (256 : ℝ) ≤ (z : ℝ) := by
    have h1 : Real.log (256 : ℝ) ≤ 1000 * C₃ := by
      have h' := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 256)
      linarith
    exact (Real.log_le_log_iff (by norm_num) hz_pos).mp (h1.trans hz_log1)
  have hz_half_ge16 : (16 : ℝ) ≤ (z : ℝ) ^ (1 / 2 : ℝ) := by
    have h16 : (16 : ℝ) ^ (2 : ℝ) ≤ (z : ℝ) := by norm_num at *; exact hz_ge_1000
    calc (16 : ℝ) = ((16 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (z : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h16 (by norm_num)
  let z₀ : ℕ := ⌊(z : ℝ) ^ (1 / 2 : ℝ)⌋₊
  have hz₀_ge16 : 16 ≤ z₀ := Nat.le_floor hz_half_ge16
  have hz₀_ge2 : 2 ≤ z₀ := by omega
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hz₀_le_half : (z₀ : ℝ) ≤ (z : ℝ) ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
  have hz₀_lt_z : z₀ < z := by
    have h1 : (z : ℝ) ^ (1 / 2 : ℝ) < (z : ℝ) := by
      simpa [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hz_gt1 : (1 : ℝ) < (z : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
    exact_mod_cast (hz₀_le_half.trans_lt h1)
  have hlogz₀_bounds := log_floor_rpow_bounds hz_half_ge16
  have hlog_half : Real.log ((z : ℝ) ^ (1 / 2 : ℝ)) = (1 / 2 : ℝ) * Real.log (z : ℝ) := by
    rw [Real.log_rpow hz_pos]
  have hlogz₀_le : Real.log (z₀ : ℝ) ≤ (1 / 2 : ℝ) * Real.log (z : ℝ) := by
    linarith [hlogz₀_bounds.2, hlog_half]
  have hlogz₀_ge : (1 / 3 : ℝ) * Real.log (z : ℝ) ≤ Real.log (z₀ : ℝ) := by
    have h1 : 1 / (z₀ : ℝ) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hz₀_ge16)
    linarith [hlogz₀_bounds.1, hlog_half]
  have hlogz₀_499 : 499 * C₃ ≤ Real.log (z₀ : ℝ) := by
    have h1 : 1 / (z₀ : ℝ) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hz₀_ge16)
    linarith [hlogz₀_bounds.1, hlog_half]
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := by linarith
  set s : ℝ := Real.log D / Real.log (z : ℝ)
  set s₀ : ℝ := Real.log D / Real.log (z₀ : ℝ)
  have hs_le_s₀ : s ≤ s₀ := div_le_div_of_nonneg_left hlogD_pos.le hlogz₀_pos (by linarith)
  have hs₀_ge_2s : 2 * s ≤ s₀ := by
    rw [le_div_iff₀ hlogz₀_pos]
    calc 2 * s * Real.log (z₀ : ℝ) ≤ 2 * s * ((1 / 2 : ℝ) * Real.log (z : ℝ)) := by
          gcongr
      _ = s * Real.log (z : ℝ) := by ring
      _ = Real.log D := div_mul_cancel₀ _ hlogz_pos.ne'
  have hs₀_ge_s10 : s + 10 ≤ s₀ := by linarith
  have hs₀_le_3s : s₀ ≤ 3 * s := by
    rw [div_le_iff₀ hlogz₀_pos]
    calc Real.log D = s * Real.log (z : ℝ) := (div_mul_cancel₀ _ hlogz_pos.ne').symm
      _ = 3 * s * ((1 / 3 : ℝ) * Real.log (z : ℝ)) := by ring
      _ ≤ 3 * s * Real.log (z₀ : ℝ) := by gcongr
  have hs₀_ge4 : 4 ≤ s₀ := by linarith
  have hs_ge4 : 4 ≤ s := by linarith
  have hz_sq_le_D : (z : ℝ) ^ 2 ≤ D := by
    have h2 : Real.log ((z : ℝ) ^ 2) ≤ Real.log D := by
      rw [Real.log_pow]; norm_num; linarith
    exact (Real.log_le_log_iff (by positivity) hD_pos).mp h2
  have hz_cube_le_D : (z : ℝ) ^ 3 ≤ D := by
    have h3 : Real.log ((z : ℝ) ^ 3) ≤ Real.log D := by
      rw [Real.log_pow]; norm_num; linarith
    exact (Real.log_le_log_iff (by positivity) hD_pos).mp h3
  have hz₀D : (z₀ : ℝ) ≤ D := (by exact_mod_cast hz₀_lt_z.le : (z₀ : ℝ) ≤ (z : ℝ)).trans hzD
  have hz₀_sq_D : (z₀ : ℝ) ^ 2 ≤ D := by
    have h1 : (z₀ : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 := by gcongr
    exact h1.trans hz_sq_le_D
  let e : ℝ → ℝ := fun t ↦ (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 4))
  have h_abel :
      (mertensProd z₀ / mertensProd z) * e s₀ +
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * e (Real.log D / Real.log (p : ℝ) - 1) ≤
        e s := by
    have hV_ratio : mertensProd z₀ / mertensProd z ≤ 4 := by
      have hr := (hC₃ z₀ z hz₀_ge2 hz₀_lt_z.le).2
      have hlog_div : Real.log (z : ℝ) / Real.log (z₀ : ℝ) ≤ 3 := by
        rw [div_le_iff₀ hlogz₀_pos]; linarith
      have h_err : 1 + C₃ / Real.log (z₀ : ℝ) ≤ 4 / 3 := by
        have h1 : C₃ / Real.log (z₀ : ℝ) ≤ 1 / 499 := by
          rw [div_le_div_iff₀ hlogz₀_pos (by norm_num)]; linarith
        linarith
      calc mertensProd z₀ / mertensProd z
          ≤ (Real.log (z : ℝ) / Real.log (z₀ : ℝ)) * (1 + C₃ / Real.log (z₀ : ℝ)) := hr
        _ ≤ 3 * (4 / 3) := by gcongr
        _ = 4 := by norm_num
    have he_s₀_le : e s₀ ≤ (1 / 1000 : ℝ) * e s := by
      have h_exp : Real.exp (-(23 / 10 : ℝ) * (s₀ - 4)) ≤
          (1 / 1000 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 4)) := by
        have h1 : Real.exp (-(23 / 10 : ℝ) * (s₀ - 4)) ≤
            Real.exp (-(23 / 10 : ℝ) * (s - 4 + 10)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-(23 / 10 : ℝ) * (s - 4 + 10)) =
            (Real.exp (23 / 10 : ℝ))⁻¹ ^ 10 * Real.exp (-(23 / 10 : ℝ) * (s - 4)) := by
          rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; ring
        have h3 : (Real.exp (23 / 10 : ℝ))⁻¹ ^ 10 ≤ (1 / 9 : ℝ) ^ 10 := by
          gcongr
          rw [one_div]
          exact inv_anti₀ (by norm_num) exp_23_div_10_gt.le
        have h4 : (1 / 9 : ℝ) ^ 10 ≤ 1 / 1000 := by norm_num
        calc Real.exp (-(23 / 10 : ℝ) * (s₀ - 4))
            ≤ (Real.exp (23 / 10 : ℝ))⁻¹ ^ 10 * Real.exp (-(23 / 10 : ℝ) * (s - 4)) := by
              rw [← h2]; exact h1
          _ ≤ (1 / 1000 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 4)) := by
              gcongr; exact (h3.trans h4)
      dsimp [e]; linarith
    have h_term1 : (mertensProd z₀ / mertensProd z) * e s₀ ≤ (4 / 1000 : ℝ) * e s := by
      have hes₀_nn : 0 ≤ e s₀ := by dsimp [e]; positivity
      calc (mertensProd z₀ / mertensProd z) * e s₀
          ≤ 4 * e s₀ := by gcongr
        _ ≤ 4 * ((1 / 1000 : ℝ) * e s) := by gcongr
        _ = (4 / 1000 : ℝ) * e s := by ring
    let g : ℝ → ℝ := fun t ↦ (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5))
    have hg_cont : ContinuousOn g (Set.Icc s s₀) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
    have hg_anti : AntitoneOn g (Set.Icc s s₀) := by
      intro a _ b _ hab
      dsimp [g]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    have hg_nn : ∀ t ∈ Set.Icc s s₀, 0 ≤ g t := fun t _ ↦ by dsimp [g]; positivity
    have h_ab := abel_sdiff_antitone_upper (fun w z hw hwz ↦ (hC₃ w z hw hwz).2)
      (by linarith) hz₀_ge2 hz₀_lt_z.le hD_gt1 hg_cont hg_anti hg_nn
    have h_eq_sum :
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * e (Real.log D / Real.log (p : ℝ) - 1) =
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp [e, g]; congr 3; ring
    -- Bound each of the 3 Abel terms with `exp_23_div_10_lt`:
    have hes_nn : 0 ≤ e s := by dsimp [e]; positivity
    have h_ab1 : (1 / s) * ∫ t in s..s₀, g t ≤ (11 / 23 : ℝ) * e s := by
      have h0 := tail_zero_moment_exp_le hs_le_s₀
      have h_int_nn : 0 ≤ ∫ t in s..s₀, g t :=
        intervalIntegral.integral_nonneg hs_le_s₀ fun t ht ↦ hg_nn t ht
      have h1 : (1 / s) * ∫ t in s..s₀, g t ≤ (1 / 10 : ℝ) * ∫ t in s..s₀, g t := by gcongr
      calc (1 / s) * ∫ t in s..s₀, g t
          ≤ (1 / 10 : ℝ) * ((10 / 23 : ℝ) * (Real.exp (23 / 10 : ℝ) * e s)) :=
            h1.trans (mul_le_mul_of_nonneg_left h0 (by norm_num))
        _ = (1 / 23 : ℝ) * (Real.exp (23 / 10 : ℝ) * e s) := by ring
        _ ≤ (1 / 23 : ℝ) * (11 * e s) := by gcongr; exact exp_23_div_10_lt.le
        _ = (11 / 23 : ℝ) * e s := by ring
    have hgs : g s = Real.exp (23 / 10 : ℝ) * e s := by
      dsimp [g, e]
      rw [← mul_assoc, mul_comm (Real.exp (23 / 10 : ℝ)) (1 / 40 : ℝ), mul_assoc, ← Real.exp_add]
      congr 2; ring
    have h_ab2 : (C₃ / Real.log (z : ℝ)) * g s ≤ (11 / 1000 : ℝ) * e s := by
      have hcz : C₃ / Real.log (z : ℝ) ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ hlogz_pos (by norm_num)]; linarith
      have hgs_nn : 0 ≤ g s := by dsimp [g]; positivity
      calc (C₃ / Real.log (z : ℝ)) * g s
          ≤ (1 / 1000 : ℝ) * g s := mul_le_mul_of_nonneg_right hcz hgs_nn
        _ = (1 / 1000 : ℝ) * (Real.exp (23 / 10 : ℝ) * e s) := by rw [hgs]
        _ ≤ (1 / 1000 : ℝ) * (11 * e s) := by gcongr; exact exp_23_div_10_lt.le
        _ = (11 / 1000 : ℝ) * e s := by ring
    have h_ab3 : (2 * C₃ / (s * Real.log D)) * ∫ t in s..s₀, t * g t ≤ (22 / 10000 : ℝ) * e s := by
      have hm := tail_moment_exp_le hs10 hs_le_s₀
      have hcz : C₃ / Real.log (z : ℝ) ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ hlogz_pos (by norm_num)]; linarith
      have h_coeff : 2 * C₃ / (s * Real.log D) * s ≤ 2 / 10000 := by
        have hD_eq : Real.log D = s * Real.log (z : ℝ) := (div_mul_cancel₀ _ hlogz_pos.ne').symm
        rw [hD_eq]
        have : 2 * C₃ / (s * (s * Real.log (z : ℝ))) * s = (2 / s) * (C₃ / Real.log (z : ℝ)) := by
          field_simp [show s ≠ 0 by linarith, hlogz_pos.ne']
        rw [this]
        have h2s : 2 / s ≤ 2 / 10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs10
        calc (2 / s) * (C₃ / Real.log (z : ℝ)) ≤ (2 / 10 : ℝ) * (1 / 1000) := by gcongr
          _ = 2 / 10000 := by norm_num
      have h_pos_coeff : 0 ≤ 2 * C₃ / (s * Real.log D) := by positivity
      calc (2 * C₃ / (s * Real.log D)) * ∫ t in s..s₀, t * g t
          ≤ (2 * C₃ / (s * Real.log D)) * (s * (Real.exp (23 / 10 : ℝ) * e s)) :=
            mul_le_mul_of_nonneg_left hm h_pos_coeff
        _ = (2 * C₃ / (s * Real.log D) * s) * (Real.exp (23 / 10 : ℝ) * e s) := by ring
        _ ≤ (2 / 10000 : ℝ) * (11 * e s) := by
            have hexp_le : Real.exp (23 / 10 : ℝ) * e s ≤ 11 * e s :=
              mul_le_mul_of_nonneg_right exp_23_div_10_lt.le hes_nn
            exact mul_le_mul h_coeff hexp_le (mul_nonneg (Real.exp_pos _).le hes_nn) (by norm_num)
        _ = (22 / 10000 : ℝ) * e s := by ring
    change ∑ p ∈ z.primesBelow \ z₀.primesBelow,
        (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) ≤
      (1 / s) * (∫ t in s..s₀, g t) + (C₃ / Real.log (z : ℝ)) * g s +
        (2 * C₃ / (s * Real.log D)) * (∫ t in s..s₀, t * g t) at h_ab
    rw [h_eq_sum]
    linarith [h_term1, h_ab, h_ab1, h_ab2, h_ab3]
  have hp_prep : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
      2 ≤ p ∧ p < z ∧ (p : ℝ) ^ 3 < D ∧ (p : ℝ) ≤ D / (p : ℝ) ∧ (p : ℝ) ^ 2 ≤ D / (p : ℝ) ∧
        4 ≤ Real.log D / Real.log (p : ℝ) - 1 ∧
        Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = Real.log D / Real.log (p : ℝ) - 1 := by
    intro p hp
    have hp_mem := Finset.mem_sdiff.mp hp
    have hp_lt : p < z := (Nat.mem_primesBelow.mp hp_mem.1).1
    have hp_prime := (Nat.mem_primesBelow.mp hp_mem.1).2
    have hp_ge2 : 2 ≤ p := hp_prime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
    have hlogp_lt : Real.log (p : ℝ) < Real.log (z : ℝ) :=
      Real.log_lt_log hp_pos (by exact_mod_cast hp_lt)
    have hp_cube : (p : ℝ) ^ 3 < D := by
      have h1 : (p : ℝ) ^ 3 < (z : ℝ) ^ 3 := by gcongr
      exact h1.trans_le hz_cube_le_D
    have hp_sq : (p : ℝ) ^ 2 ≤ D / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]; linarith [show (p : ℝ) ^ 2 * (p : ℝ) = (p : ℝ) ^ 3 by ring]
    have hp_le : (p : ℝ) ≤ D / (p : ℝ) := by
      have h1 : (p : ℝ) ≤ (p : ℝ) ^ 2 := le_self_pow₀ (by exact_mod_cast hp_prime.one_lt.le) (by norm_num)
      exact h1.trans hp_sq
    have hs_p_gt : s < Real.log D / Real.log (p : ℝ) :=
      div_lt_div_of_pos_left hlogD_pos hlogp_pos hlogp_lt
    have hs_p1 : 4 ≤ Real.log D / Real.log (p : ℝ) - 1 := by linarith
    have h_div_log : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = Real.log D / Real.log (p : ℝ) - 1 := by
      rw [Real.log_div hD_pos.ne' hp_pos.ne', sub_div, div_self hlogp_pos.ne']
    exact ⟨hp_ge2, hp_lt, hp_cube, hp_le, hp_sq, hs_p1, h_div_log⟩
  have hV₀z_nn : 0 ≤ mertensProd z₀ / mertensProd z :=
    div_nonneg (mertensProd_pos z₀).le (mertensProd_pos z).le
  have hlogz₀_L : max (15 * B) (1000 * C₃) ≤ Real.log (z₀ : ℝ) := by linarith
  have hlogp_L : ∀ p ∈ z.primesBelow \ z₀.primesBelow, max (15 * B) (1000 * C₃) ≤ Real.log (p : ℝ) := by
    intro p hp
    have hp_mem := Finset.mem_sdiff.mp hp
    have hp_prime := (Nat.mem_primesBelow.mp hp_mem.1).2
    have hp_ge_z₀ : z₀ ≤ p := by
      by_contra hlt
      exact hp_mem.2 (Nat.mem_primesBelow.mpr ⟨lt_of_not_ge hlt, hp_prime⟩)
    exact hlogz₀_L.trans (Real.log_le_log hz₀_pos (by exact_mod_cast hp_ge_z₀))
  constructor
  · rw [deltaPlus_buchstab hD_gt1.le hz₀_ge2 hz₀_lt_z.le hzD]
    have h_filt1 :
        ((z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ (p : ℝ) ^ 3 < D)) =
          z.primesBelow \ z₀.primesBelow :=
      Finset.filter_true_of_mem fun p hp ↦ (hp_prep p hp).2.2.1
    have h_filt2 :
        ((z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ ¬ (p : ℝ) ^ 3 < D)) = ∅ :=
      Finset.filter_false_of_mem fun p hp ↦ not_not.mpr (hp_prep p hp).2.2.1
    rw [h_filt1, h_filt2, Finset.sum_empty, add_zero]
    have h_init := (ih z₀ hz₀_ge2 hlogz₀_L hz₀_lt_z D).1 hz₀D
    rw [riPhiUpper_sub_one_eq_of_four_le hs₀_ge4] at h_init
    have h_init_w : deltaPlus D z₀ ≤ K * wDamp B z * e s₀ :=
      h_init.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (wDamp_mono_prime hB hz₀_ge2 hz₀_lt_z) hK) (by positivity))
    have h_sum_le :
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaMinus (D / (p : ℝ)) p ≤
          K * wDamp B z * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * e (Real.log D / Real.log (p : ℝ) - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨hp2, hp_lt, _, _, hp_sq, hs_p1, h_div_log⟩ := hp_prep p hp
      have h_ih := (ih p hp2 (hlogp_L p hp) hp_lt (D / (p : ℝ))).2 hp_sq
      rw [h_div_log, one_sub_riPhiLower_eq_of_four_le hs_p1] at h_ih
      have h_ih_w : deltaMinus (D / (p : ℝ)) p ≤
          K * wDamp B z * e (Real.log D / Real.log (p : ℝ) - 1) :=
        h_ih.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (wDamp_mono_prime hB hp2 hp_lt) hK) (by positivity))
      have h_coeff_nn : 0 ≤ mertensProd p / ((p : ℝ) * mertensProd z) :=
        div_nonneg (mertensProd_pos p).le (mul_nonneg (Nat.cast_nonneg p) (mertensProd_pos z).le)
      calc (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaMinus (D / (p : ℝ)) p
          ≤ (mertensProd p / ((p : ℝ) * mertensProd z)) *
              (K * wDamp B z * e (Real.log D / Real.log (p : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left h_ih_w h_coeff_nn
        _ = K * wDamp B z *
              ((mertensProd p / ((p : ℝ) * mertensProd z)) * e (Real.log D / Real.log (p : ℝ) - 1)) := by
            ring
    rw [riPhiUpper_sub_one_eq_of_four_le hs_ge4]
    calc (mertensProd z₀ / mertensProd z) * deltaPlus D z₀ +
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaMinus (D / (p : ℝ)) p
        ≤ (mertensProd z₀ / mertensProd z) * (K * wDamp B z * e s₀) +
          K * wDamp B z * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * e (Real.log D / Real.log (p : ℝ) - 1) :=
          add_le_add (mul_le_mul_of_nonneg_left h_init_w hV₀z_nn) h_sum_le
      _ = K * wDamp B z * ((mertensProd z₀ / mertensProd z) * e s₀ +
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * e (Real.log D / Real.log (p : ℝ) - 1)) := by
          ring
      _ ≤ K * wDamp B z * e s :=
          mul_le_mul_of_nonneg_left h_abel (mul_nonneg hK h_wDamp_nn)
  · rw [deltaMinus_buchstab hD_gt1.le hz₀_ge2 hz₀_lt_z.le hzD]
    have h_init := (ih z₀ hz₀_ge2 hlogz₀_L hz₀_lt_z D).2 hz₀_sq_D
    rw [one_sub_riPhiLower_eq_of_four_le hs₀_ge4] at h_init
    have h_init_w : deltaMinus D z₀ ≤ K * wDamp B z * e s₀ :=
      h_init.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (wDamp_mono_prime hB hz₀_ge2 hz₀_lt_z) hK) (by positivity))
    have h_sum_le :
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaPlus (D / (p : ℝ)) p ≤
          K * wDamp B z * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * e (Real.log D / Real.log (p : ℝ) - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨hp2, hp_lt, _, hp_le, _, hs_p1, h_div_log⟩ := hp_prep p hp
      have h_ih := (ih p hp2 (hlogp_L p hp) hp_lt (D / (p : ℝ))).1 hp_le
      rw [h_div_log, riPhiUpper_sub_one_eq_of_four_le hs_p1] at h_ih
      have h_ih_w : deltaPlus (D / (p : ℝ)) p ≤
          K * wDamp B z * e (Real.log D / Real.log (p : ℝ) - 1) :=
        h_ih.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (wDamp_mono_prime hB hp2 hp_lt) hK) (by positivity))
      have h_coeff_nn : 0 ≤ mertensProd p / ((p : ℝ) * mertensProd z) :=
        div_nonneg (mertensProd_pos p).le (mul_nonneg (Nat.cast_nonneg p) (mertensProd_pos z).le)
      calc (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaPlus (D / (p : ℝ)) p
          ≤ (mertensProd p / ((p : ℝ) * mertensProd z)) *
              (K * wDamp B z * e (Real.log D / Real.log (p : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left h_ih_w h_coeff_nn
        _ = K * wDamp B z *
              ((mertensProd p / ((p : ℝ) * mertensProd z)) * e (Real.log D / Real.log (p : ℝ) - 1)) := by
            ring
    rw [one_sub_riPhiLower_eq_of_four_le hs_ge4]
    calc (mertensProd z₀ / mertensProd z) * deltaMinus D z₀ +
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaPlus (D / (p : ℝ)) p
        ≤ (mertensProd z₀ / mertensProd z) * (K * wDamp B z * e s₀) +
          K * wDamp B z * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * e (Real.log D / Real.log (p : ℝ) - 1) :=
          add_le_add (mul_le_mul_of_nonneg_left h_init_w hV₀z_nn) h_sum_le
      _ = K * wDamp B z * ((mertensProd z₀ / mertensProd z) * e s₀ +
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * e (Real.log D / Real.log (p : ℝ) - 1)) := by
          ring
      _ ≤ K * wDamp B z * e s :=
          mul_le_mul_of_nonneg_left h_abel (mul_nonneg hK h_wDamp_nn)

private lemma lemma3_mid_plus_part1
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_nn : 0 ≤ C₃)
    {z z₀ : ℕ} (hz₀_ge2 : 2 ≤ z₀) (hz₀_lt_z : z₀ < z)
    (hlogz₀_ge_z : (1 / 5 : ℝ) * Real.log (z : ℝ) ≤ Real.log (z₀ : ℝ))
    {D : ℝ} (hD_gt1 : 1 < D)
    (hs3 : 3 ≤ Real.log D / Real.log (z : ℝ))
    (hs₀_le13 : Real.log D / Real.log (z₀ : ℝ) ≤ 13) :
    (mertensProd z₀ / mertensProd z) * (riPhiUpper (Real.log D / Real.log (z₀ : ℝ)) - 1) +
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
        (mertensProd p / ((p : ℝ) * mertensProd z)) *
          (1 - riPhiLower (Real.log D / Real.log (p : ℝ) - 1)) ≤
      (riPhiUpper (Real.log D / Real.log (z : ℝ)) - 1) + 10500 * (C₃ / Real.log (z : ℝ)) := by
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  set s : ℝ := Real.log D / Real.log (z : ℝ)
  set s₀ : ℝ := Real.log D / Real.log (z₀ : ℝ)
  have hs_le_s₀ : s ≤ s₀ :=
    div_le_div_of_nonneg_left hlogD_pos.le hlogz₀_pos (Real.log_le_log hz₀_pos (by exact_mod_cast hz₀_lt_z.le))
  let g : ℝ → ℝ := fun t ↦ 1 - riPhiLower (t - 1)
  obtain ⟨_, hU_anti, _, hL_cont, hL_mono, _⟩ := riPhi_continuous_mono_and_range
  have hg_cont : ContinuousOn g (Set.Icc s s₀) :=
    continuousOn_const.sub (hL_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ show (2 : ℝ) ≤ t - 1 by linarith [ht.1, hs3])
  have hg_anti : AntitoneOn g (Set.Icc s s₀) := by
    intro a ha b hb hab
    dsimp [g]
    linarith [hL_mono (by linarith [ha.1, hs3] : (2 : ℝ) ≤ a - 1)
      (by linarith [hb.1, hs3] : (2 : ℝ) ≤ b - 1) (by linarith)]
  have hg_nn : ∀ t ∈ Set.Icc s s₀, 0 ≤ g t := fun t ht ↦
    (one_sub_riPhiLower_pos (by linarith [ht.1, hs3])).le
  have h_ab :
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) ≤
        (1 / s) * (∫ t in s..s₀, g t) + (C₃ / Real.log (z : ℝ)) * g s +
          (2 * C₃ / (s * Real.log D)) * (∫ t in s..s₀, t * g t) :=
    abel_sdiff_antitone_upper hC₃ hC₃_nn hz₀_ge2 hz₀_lt_z.le hD_gt1 hg_cont hg_anti hg_nn
  have h_tail := riPhi_tail_int_le hs3 hs_le_s₀
  have h_V_diff : (mertensProd z₀ / mertensProd z) * (riPhiUpper s₀ - 1) -
      (s₀ / s) * (riPhiUpper s₀ - 1) ≤ 25 * (C₃ / Real.log (z : ℝ)) * (riPhiUpper s - 1) := by
    have hr := hC₃ z₀ z hz₀_ge2 hz₀_lt_z.le
    have h_s0s_eq : Real.log (z : ℝ) / Real.log (z₀ : ℝ) = s₀ / s := by
      dsimp [s, s₀]; field_simp [hlogz_pos.ne', hlogz₀_pos.ne', hlogD_pos.ne']
    rw [h_s0s_eq] at hr
    have hU_s₀_le : riPhiUpper s₀ - 1 ≤ riPhiUpper s - 1 := by
      linarith [hU_anti (by linarith : (1 : ℝ) ≤ s) (by linarith : (1 : ℝ) ≤ s₀) hs_le_s₀]
    have h_s0s_le : s₀ / s ≤ 5 := by rw [div_le_iff₀ (by linarith : 0 < s)]; linarith
    have h_err : C₃ / Real.log (z₀ : ℝ) ≤ 5 * (C₃ / Real.log (z : ℝ)) := by
      calc C₃ / Real.log (z₀ : ℝ) ≤ C₃ / ((1 / 5 : ℝ) * Real.log (z : ℝ)) :=
            div_le_div_of_nonneg_left hC₃_nn (by linarith) hlogz₀_ge_z
        _ = 5 * (C₃ / Real.log (z : ℝ)) := by ring
    have hU_nn : 0 ≤ riPhiUpper s₀ - 1 := (riPhiUpper_sub_one_pos (by linarith)).le
    calc (mertensProd z₀ / mertensProd z) * (riPhiUpper s₀ - 1) - (s₀ / s) * (riPhiUpper s₀ - 1)
        ≤ ((s₀ / s) * (1 + C₃ / Real.log (z₀ : ℝ))) * (riPhiUpper s₀ - 1) -
            (s₀ / s) * (riPhiUpper s₀ - 1) := by gcongr
      _ = (s₀ / s) * (C₃ / Real.log (z₀ : ℝ)) * (riPhiUpper s₀ - 1) := by ring
      _ ≤ 5 * (5 * (C₃ / Real.log (z : ℝ))) * (riPhiUpper s - 1) := by gcongr
      _ = 25 * (C₃ / Real.log (z : ℝ)) * (riPhiUpper s - 1) := by ring
  have hU_lb_5 : ∀ t : ℝ, 3 ≤ t → t ≤ 5 → (1 / 440 : ℝ) ≤ riPhiUpper t - 1 := by
    intro t ht3 ht5
    have h1 : riPhiUpper 5 ≤ riPhiUpper t :=
      hU_anti (show (1 : ℝ) ≤ t by linarith) (by norm_num : (1 : ℝ) ≤ 5) ht5
    have h5 : riPhiUpper 5 - 1 = (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ)) := by
      have h := riPhiUpper_sub_one_eq_of_four_le (by norm_num : (4 : ℝ) ≤ 5)
      norm_num at h; exact h
    have h2 : (1 / 440 : ℝ) ≤ (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ)) := by
      rw [Real.exp_neg]
      have hinv : (1 / 11 : ℝ) ≤ (Real.exp (23 / 10 : ℝ))⁻¹ := by
        rw [one_div]; exact inv_anti₀ (Real.exp_pos _) exp_23_div_10_lt.le
      linarith
    linarith
  have h_ab2 : (C₃ / Real.log (z : ℝ)) * g s ≤ 880 * (C₃ / Real.log (z : ℝ)) * (riPhiUpper s - 1) := by
    by_cases hs5 : 5 ≤ s
    · have hgs : g s = Real.exp (23 / 10 : ℝ) * (riPhiUpper s - 1) := by
        dsimp [g]
        rw [one_sub_riPhiLower_eq_of_four_le (by linarith),
          riPhiUpper_sub_one_eq_of_four_le (by linarith)]
        rw [← mul_assoc, mul_comm (Real.exp (23 / 10 : ℝ)) (1 / 40 : ℝ), mul_assoc, ← Real.exp_add]
        congr 2; ring
      have hgs_le : g s ≤ 880 * (riPhiUpper s - 1) := by
        rw [hgs]
        exact mul_le_mul_of_nonneg_right (exp_23_div_10_lt.le.trans (by norm_num : (11 : ℝ) ≤ 880))
          (riPhiUpper_sub_one_pos (by linarith)).le
      calc (C₃ / Real.log (z : ℝ)) * g s
          ≤ (C₃ / Real.log (z : ℝ)) * (880 * (riPhiUpper s - 1)) := by gcongr
        _ = 880 * (C₃ / Real.log (z : ℝ)) * (riPhiUpper s - 1) := by ring
    · have hs_lt5 : s < 5 := lt_of_not_ge hs5
      have hgs_le2 : g s ≤ 2 := one_sub_riPhiLower_le_two (by linarith)
      have hU_lb := hU_lb_5 s hs3 hs_lt5.le
      have hgs_le : g s ≤ 880 * (riPhiUpper s - 1) := by linarith
      calc (C₃ / Real.log (z : ℝ)) * g s
          ≤ (C₃ / Real.log (z : ℝ)) * (880 * (riPhiUpper s - 1)) := by gcongr
        _ = 880 * (C₃ / Real.log (z : ℝ)) * (riPhiUpper s - 1) := by ring
  have h_ab3 : (2 * C₃ / (s * Real.log D)) * ∫ t in s..s₀, t * g t ≤
      2500 * (C₃ / Real.log (z : ℝ)) * (riPhiUpper s - 1) := by
    have hD_eq : Real.log D = s * Real.log (z : ℝ) := (div_mul_cancel₀ _ hlogz_pos.ne').symm
    have h_coeff : 2 * C₃ / (s * Real.log D) = (2 / s ^ 2) * (C₃ / Real.log (z : ℝ)) := by
      rw [hD_eq]; field_simp [show s ≠ 0 by linarith, hlogz_pos.ne']
    rw [h_coeff]
    by_cases hs5 : 5 ≤ s
    · have h_int_le : ∫ t in s..s₀, t * g t ≤ 63 * (riPhiUpper s - 1) := by
        have h_eq : ∫ t in s..s₀, t * g t =
            ∫ t in s..s₀, t * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5))) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le hs_le_s₀] at ht
          dsimp [g]
          rw [one_sub_riPhiLower_eq_of_four_le (by linarith [ht.1])]
          congr 3; ring
        rw [h_eq]
        have h_13 : ∫ t in s..s₀, t * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5))) ≤
            ∫ t in s..s₀, 13 * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5))) := by
          have hcont1 : Continuous (fun t : ℝ ↦ t * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5)))) :=
            continuous_id.mul (continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul (continuous_id.sub continuous_const))))
          have hcont2 : Continuous (fun t : ℝ ↦ 13 * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5)))) :=
            continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul (continuous_id.sub continuous_const))))
          refine intervalIntegral.integral_mono_on hs_le_s₀ (hcont1.intervalIntegrable _ _)
            (hcont2.intervalIntegrable _ _) fun t ht ↦ ?_
          exact mul_le_mul_of_nonneg_right (ht.2.trans hs₀_le13) (by positivity)
        have h0 := tail_zero_moment_exp_le hs_le_s₀
        have hU_eq := riPhiUpper_sub_one_eq_of_four_le (by linarith : 4 ≤ s)
        calc ∫ t in s..s₀, t * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5)))
            ≤ 13 * ∫ t in s..s₀, ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5))) := by
              rw [intervalIntegral.integral_const_mul] at h_13; exact h_13
          _ ≤ 13 * ((10 / 23 : ℝ) * (Real.exp (23 / 10 : ℝ) * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 4))))) := by
              gcongr
          _ = 13 * ((10 / 23 : ℝ) * (Real.exp (23 / 10 : ℝ) * (riPhiUpper s - 1))) := by rw [← hU_eq]
          _ ≤ 13 * ((10 / 23 : ℝ) * (11 * (riPhiUpper s - 1))) := by
              have hU_nn := (riPhiUpper_sub_one_pos (by linarith : (1 : ℝ) ≤ s)).le
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right exp_23_div_10_lt.le hU_nn)
                  (by norm_num))
                (by norm_num)
          _ ≤ 63 * (riPhiUpper s - 1) := by
              have hU_nn := (riPhiUpper_sub_one_pos (by linarith : (1 : ℝ) ≤ s)).le
              linarith only [hU_nn]
      have h2s : 2 / s ^ 2 ≤ 2 / 25 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
      have h_nn : 0 ≤ ∫ t in s..s₀, t * g t :=
        intervalIntegral.integral_nonneg hs_le_s₀ fun t ht ↦ mul_nonneg (by linarith [ht.1]) (hg_nn t ht)
      calc (2 / s ^ 2) * (C₃ / Real.log (z : ℝ)) * ∫ t in s..s₀, t * g t
          ≤ (2 / 25 : ℝ) * (C₃ / Real.log (z : ℝ)) * (63 * (riPhiUpper s - 1)) := by gcongr
        _ ≤ 2500 * (C₃ / Real.log (z : ℝ)) * (riPhiUpper s - 1) := by
            have h_nn2 : 0 ≤ (C₃ / Real.log (z : ℝ)) * (riPhiUpper s - 1) :=
              mul_nonneg (by positivity) (riPhiUpper_sub_one_pos (by linarith)).le
            linarith
    · have hs_lt5 : s < 5 := lt_of_not_ge hs5
      have hm := full_moment_lower_le hs3 hs_le_s₀
      have hU_lb := hU_lb_5 s hs3 hs_lt5.le
      have h2s : 2 / s ^ 2 ≤ 2 / 9 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
      have h_nn : 0 ≤ ∫ t in s..s₀, t * g t :=
        intervalIntegral.integral_nonneg hs_le_s₀ fun t ht ↦ mul_nonneg (by linarith [ht.1]) (hg_nn t ht)
      calc (2 / s ^ 2) * (C₃ / Real.log (z : ℝ)) * ∫ t in s..s₀, t * g t
          ≤ (2 / 9 : ℝ) * (C₃ / Real.log (z : ℝ)) * 25 := by gcongr
        _ = (50 / 9 : ℝ) * (C₃ / Real.log (z : ℝ)) := by ring
        _ ≤ (50 / 9 : ℝ) * (C₃ / Real.log (z : ℝ)) * (440 * (riPhiUpper s - 1)) := by
            have h_c_nn : 0 ≤ (C₃ / Real.log (z : ℝ)) := by positivity
            nlinarith
        _ ≤ 2500 * (C₃ / Real.log (z : ℝ)) * (riPhiUpper s - 1) := by
            have h_nn2 : 0 ≤ (C₃ / Real.log (z : ℝ)) * (riPhiUpper s - 1) :=
              mul_nonneg (by positivity) (riPhiUpper_sub_one_pos (by linarith)).le
            linarith
  have hU_le3 : riPhiUpper s - 1 ≤ 3 := riPhiUpper_sub_one_le_three (by linarith)
  have h_err_ub : 3405 * (C₃ / Real.log (z : ℝ)) * (riPhiUpper s - 1) ≤
      10500 * (C₃ / Real.log (z : ℝ)) := by
    have hc_nn : 0 ≤ C₃ / Real.log (z : ℝ) := by positivity
    calc 3405 * (C₃ / Real.log (z : ℝ)) * (riPhiUpper s - 1)
        ≤ 3405 * (C₃ / Real.log (z : ℝ)) * 3 := by gcongr
      _ ≤ 10500 * (C₃ / Real.log (z : ℝ)) := by linarith
  have h_main :
      (mertensProd z₀ / mertensProd z) * (riPhiUpper s₀ - 1) +
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) ≤
        (riPhiUpper s - 1) + 3405 * (C₃ / Real.log (z : ℝ)) * (riPhiUpper s - 1) := by
    linarith only [h_ab, h_tail, h_V_diff, h_ab2, h_ab3]
  exact h_main.trans (by linarith only [h_err_ub])

private lemma lemma3_mid_plus
    {C₃ B K : ℝ} (hC₃_ge1 : 1 ≤ C₃)
    (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hB_ge : 8000000 * C₃ / ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * 8)) ≤ B)
    (hK : 0 ≤ K)
    {z : ℕ} (hz_log17 : 17 * max (15 * B) (1000 * C₃) ≤ Real.log (z : ℝ))
    (ih : ∀ w : ℕ, 2 ≤ w → max (15 * B) (1000 * C₃) ≤ Real.log (w : ℝ) → w < z → ∀ D : ℝ,
      ((w : ℝ) ≤ D → deltaPlus D w ≤ K * wDamp B w * (riPhiUpper (Real.log D / Real.log (w : ℝ)) - 1)) ∧
      ((w : ℝ) ^ 2 ≤ D → deltaMinus D w ≤ K * wDamp B w * (1 - riPhiLower (Real.log D / Real.log (w : ℝ)))))
    {D : ℝ} (hzD : (z : ℝ) ≤ D) (hs3 : 3 ≤ Real.log D / Real.log (z : ℝ))
    (hs10 : Real.log D / Real.log (z : ℝ) < 10) :
    deltaPlus D z ≤ K * wDamp B z * (riPhiUpper (Real.log D / Real.log (z : ℝ)) - 1) := by
  have hB : 0 ≤ B := by
    have h1 : (0 : ℝ) < (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * 8) := by positivity
    exact le_trans (div_nonneg (mul_nonneg (by norm_num) (by linarith)) h1.le) hB_ge
  have hL_nn : 0 ≤ max (15 * B) (1000 * C₃) := le_max_of_le_left (by linarith)
  have hz_log : max (15 * B) (1000 * C₃) ≤ Real.log (z : ℝ) := by linarith
  have hz_log1 : 1000 * C₃ ≤ Real.log (z : ℝ) := (le_max_right _ _).trans hz_log
  have hz_gt1 : 1 < z := by
    by_contra h
    have hz1 : z ≤ 1 := Nat.le_of_not_lt h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz1 with rfl | rfl
    · simp only [Nat.cast_zero, Real.log_zero] at hz_log1; linarith
    · simp only [Nat.cast_one, Real.log_one] at hz_log1; linarith
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith
  have hD_pos : 0 < D := lt_of_lt_of_le hz_pos hzD
  have hD_gt1 : 1 < D := lt_of_lt_of_le (by exact_mod_cast hz_gt1) hzD
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  set s : ℝ := Real.log D / Real.log (z : ℝ)
  have hDa11 : D ^ (1 / 11 : ℝ) ≤ (z : ℝ) := by
    have hlog_lt : Real.log (D ^ (1 / 11 : ℝ)) ≤ Real.log (z : ℝ) := by
      rw [Real.log_rpow hD_pos]
      have h1 : Real.log D < 10 * Real.log (z : ℝ) := (div_lt_iff₀ hlogz_pos).mp hs10
      linarith
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hD_pos _) hz_pos).mp hlog_lt
  obtain ⟨hw₁_ge2, _, hw₂_le_z, h_win_lb⟩ :=
    mertens_window_lower hC₃_ge1 hC₃ (by norm_num : (1 : ℝ) ≤ 11)
      (by norm_num : (11 : ℝ) + 1 ≤ 12) (by norm_num : (12 : ℝ) ≤ 12) hz_log1 hzD hDa11
  let z₀ : ℕ := ⌊D ^ (1 / 12 : ℝ)⌋₊
  let w₂ : ℕ := ⌊D ^ (1 / 11 : ℝ)⌋₊
  have hz₀_lt_z : z₀ < z := by
    have h1 : D ^ (1 / 12 : ℝ) < (z : ℝ) := by
      have hlog : Real.log (D ^ (1 / 12 : ℝ)) < Real.log (z : ℝ) := by
        rw [Real.log_rpow hD_pos]
        have h1' : Real.log D < 10 * Real.log (z : ℝ) := (div_lt_iff₀ hlogz_pos).mp hs10
        linarith
      exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos hD_pos _) hz_pos).mp hlog
    exact_mod_cast (Nat.floor_le (Real.rpow_nonneg hD_pos.le _)).trans_lt h1
  have hlogD_ge3 : 3 * Real.log (z : ℝ) ≤ Real.log D := (le_div_iff₀ hlogz_pos).mp hs3
  have hD_12_ge16 : 16 ≤ D ^ (1 / 12 : ℝ) := by
    have h1 : Real.log (16 : ℝ) ≤ Real.log (D ^ (1 / 12 : ℝ)) := by
      rw [Real.log_rpow hD_pos]
      have h16 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)
      linarith
    exact (Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hD_pos _)).mp h1
  have hz₀_ge16 : 16 ≤ z₀ := Nat.le_floor hD_12_ge16
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hlogz₀_bounds := log_floor_rpow_bounds hD_12_ge16
  have hlogz₀_ge : (1 / 13 : ℝ) * Real.log D ≤ Real.log (z₀ : ℝ) := by
    have h1 : 1 / (z₀ : ℝ) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hz₀_ge16)
    have hlog12 : Real.log (D ^ (1 / 12 : ℝ)) = (1 / 12 : ℝ) * Real.log D := by
      rw [Real.log_rpow hD_pos]
    linarith [hlogz₀_bounds.1]
  have hlogz₀_ge_z : (1 / 5 : ℝ) * Real.log (z : ℝ) ≤ Real.log (z₀ : ℝ) := by linarith
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := by linarith
  set s₀ : ℝ := Real.log D / Real.log (z₀ : ℝ)
  have hs₀_le13 : s₀ ≤ 13 := by rw [div_le_iff₀ hlogz₀_pos]; linarith
  have hz_cube_le_D : (z : ℝ) ^ 3 ≤ D := by
    have h3 : Real.log ((z : ℝ) ^ 3) ≤ Real.log D := by
      rw [Real.log_pow]; norm_num; linarith
    exact (Real.log_le_log_iff (by positivity) hD_pos).mp h3
  have hz₀D : (z₀ : ℝ) ≤ D := (by exact_mod_cast hz₀_lt_z.le : (z₀ : ℝ) ≤ (z : ℝ)).trans hzD
  rw [deltaPlus_buchstab hD_gt1.le hw₁_ge2 hz₀_lt_z.le hzD]
  have hp_prep : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
      2 ≤ p ∧ p < z ∧ (p : ℝ) ^ 3 < D ∧ (p : ℝ) ^ 2 ≤ D / (p : ℝ) ∧
        3 ≤ Real.log D / Real.log (p : ℝ) ∧
        Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = Real.log D / Real.log (p : ℝ) - 1 := by
    intro p hp
    have hp_mem := Finset.mem_sdiff.mp hp
    have hp_lt : p < z := (Nat.mem_primesBelow.mp hp_mem.1).1
    have hp_prime := (Nat.mem_primesBelow.mp hp_mem.1).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
    have hlogp_lt : Real.log (p : ℝ) < Real.log (z : ℝ) :=
      Real.log_lt_log hp_pos (by exact_mod_cast hp_lt)
    have hp_cube : (p : ℝ) ^ 3 < D := by
      have h1 : (p : ℝ) ^ 3 < (z : ℝ) ^ 3 := by gcongr
      exact h1.trans_le hz_cube_le_D
    have hp_sq : (p : ℝ) ^ 2 ≤ D / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]; linarith [show (p : ℝ) ^ 2 * (p : ℝ) = (p : ℝ) ^ 3 by ring]
    have hsp : 3 ≤ Real.log D / Real.log (p : ℝ) :=
      hs3.trans (div_le_div_of_nonneg_left hlogD_pos.le hlogp_pos hlogp_lt.le)
    have hdiv : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = Real.log D / Real.log (p : ℝ) - 1 := by
      rw [Real.log_div hD_pos.ne' hp_pos.ne', sub_div, div_self hlogp_pos.ne']
    exact ⟨hp_prime.two_le, hp_lt, hp_cube, hp_sq, hsp, hdiv⟩
  have h_filt1 :
      ((z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ (p : ℝ) ^ 3 < D)) =
        z.primesBelow \ z₀.primesBelow :=
    Finset.filter_true_of_mem fun p hp ↦ (hp_prep p hp).2.2.1
  have h_filt2 :
      ((z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ ¬ (p : ℝ) ^ 3 < D)) = ∅ :=
    Finset.filter_false_of_mem fun p hp ↦ not_not.mpr (hp_prep p hp).2.2.1
  rw [h_filt1, h_filt2, Finset.sum_empty, add_zero]
  let g : ℝ → ℝ := fun t ↦ 1 - riPhiLower (t - 1)
  have hlogz₀_L : max (15 * B) (1000 * C₃) ≤ Real.log (z₀ : ℝ) := by linarith
  have hlogp_L : ∀ p ∈ z.primesBelow \ z₀.primesBelow, max (15 * B) (1000 * C₃) ≤ Real.log (p : ℝ) := by
    intro p hp
    have hp_mem := Finset.mem_sdiff.mp hp
    have hp_prime := (Nat.mem_primesBelow.mp hp_mem.1).2
    have hp_ge_z₀ : z₀ ≤ p := by
      by_contra hlt
      exact hp_mem.2 (Nat.mem_primesBelow.mpr ⟨lt_of_not_ge hlt, hp_prime⟩)
    exact hlogz₀_L.trans (Real.log_le_log hz₀_pos (by exact_mod_cast hp_ge_z₀))
  have h_main_sum :
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaMinus (D / (p : ℝ)) p ≤
        K * wDamp B z * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) -
          K * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨hp2, hp_lt, _, hp_sq, _, hdiv⟩ := hp_prep p hp
    have h_ih := (ih p hp2 (hlogp_L p hp) hp_lt (D / (p : ℝ))).2 hp_sq
    rw [hdiv] at h_ih
    have h_coeff_nn : 0 ≤ mertensProd p / ((p : ℝ) * mertensProd z) :=
      div_nonneg (mertensProd_pos p).le (mul_nonneg (Nat.cast_nonneg p) (mertensProd_pos z).le)
    calc (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaMinus (D / (p : ℝ)) p
        ≤ (mertensProd p / ((p : ℝ) * mertensProd z)) *
            (K * wDamp B p * g (Real.log D / Real.log (p : ℝ))) :=
          mul_le_mul_of_nonneg_left h_ih h_coeff_nn
      _ = K * wDamp B z *
            ((mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ))) -
          K * ((mertensProd p / ((p : ℝ) * mertensProd z)) *
            ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ)))) := by
          dsimp [g]; ring
  have hw_nn : 0 ≤ wDamp B z := by
    have h15 : 15 * B ≤ Real.log (z : ℝ) := (le_max_left _ _).trans hz_log
    have h1 : B / Real.log (z : ℝ) ≤ 1 / 15 := by
      rw [div_le_div_iff₀ hlogz_pos (by norm_num)]; linarith
    dsimp [wDamp]; linarith
  have hw_le1 : wDamp B z ≤ 1 := wDamp_le_one hB (by omega)
  have hV₀z_nn : 0 ≤ mertensProd z₀ / mertensProd z :=
    div_nonneg (mertensProd_pos z₀).le (mertensProd_pos z).le
  have h_init := (ih z₀ hw₁_ge2 hlogz₀_L hz₀_lt_z D).1 hz₀D
  have hlogz₀_le_z : Real.log (z₀ : ℝ) ≤ Real.log (z : ℝ) :=
    Real.log_le_log hz₀_pos (by exact_mod_cast hz₀_lt_z.le)
  have hs₀_ge3 : 3 ≤ s₀ := by
    rw [le_div_iff₀ hlogz₀_pos]; linarith
  have h_init_w : deltaPlus D z₀ ≤ K * wDamp B z * (riPhiUpper s₀ - 1) :=
    h_init.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (wDamp_mono_prime hB hw₁_ge2 hz₀_lt_z) hK)
      (riPhiUpper_sub_one_pos (by linarith)).le)
  have hp1 := lemma3_mid_plus_part1 (fun w z hw hwz ↦ (hC₃ w z hw hwz).2) (by linarith)
    hw₁_ge2 hz₀_lt_z hlogz₀_ge_z hD_gt1 hs3 hs₀_le13
  change (mertensProd z₀ / mertensProd z) * (riPhiUpper s₀ - 1) +
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
        (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) ≤
      (riPhiUpper s - 1) + 10500 * (C₃ / Real.log (z : ℝ)) at hp1
  have h_part1 :
      (mertensProd z₀ / mertensProd z) * deltaPlus D z₀ +
        K * wDamp B z * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) ≤
        K * wDamp B z * (riPhiUpper s - 1) + K * (10500 * (C₃ / Real.log (z : ℝ))) := by
    calc (mertensProd z₀ / mertensProd z) * deltaPlus D z₀ +
          K * wDamp B z * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ))
        ≤ (mertensProd z₀ / mertensProd z) * (K * wDamp B z * (riPhiUpper s₀ - 1)) +
          K * wDamp B z * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left h_init_w hV₀z_nn) le_rfl
      _ = K * wDamp B z * ((mertensProd z₀ / mertensProd z) * (riPhiUpper s₀ - 1) +
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ))) := by
          ring
      _ ≤ K * wDamp B z * ((riPhiUpper s - 1) + 10500 * (C₃ / Real.log (z : ℝ))) := by gcongr
      _ = K * wDamp B z * (riPhiUpper s - 1) + (K * wDamp B z) * (10500 * (C₃ / Real.log (z : ℝ))) := by
          ring
      _ ≤ K * wDamp B z * (riPhiUpper s - 1) + K * (10500 * (C₃ / Real.log (z : ℝ))) := by
          gcongr
          exact mul_le_of_le_one_right hK hw_le1
  let c_low : ℝ := (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * 8)
  have h_part2 :
      (c_low / 200 : ℝ) * (B / Real.log (z : ℝ)) ≤
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) *
            ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ))) := by
    have h_sub : w₂.primesBelow \ z₀.primesBelow ⊆ z.primesBelow \ z₀.primesBelow := by
      intro p hp
      rw [Finset.mem_sdiff] at hp ⊢
      exact ⟨Nat.primesBelow_mono hw₂_le_z hp.1, hp.2⟩
    have h_term_nn : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
        0 ≤ (mertensProd p / ((p : ℝ) * mertensProd z)) *
          ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ))) := by
      intro p hp
      obtain ⟨hp2, hp_lt, _, _, hsp, _⟩ := hp_prep p hp
      have hw_diff : 0 ≤ wDamp B z - wDamp B p := sub_nonneg.mpr (wDamp_mono_prime hB hp2 hp_lt)
      have hgp : 0 ≤ g (Real.log D / Real.log (p : ℝ)) :=
        (one_sub_riPhiLower_pos (by linarith)).le
      have hc_nn : 0 ≤ mertensProd p / ((p : ℝ) * mertensProd z) :=
        div_nonneg (mertensProd_pos p).le (mul_nonneg (Nat.cast_nonneg p) (mertensProd_pos z).le)
      exact mul_nonneg hc_nn (mul_nonneg hw_diff hgp)
    have h_win_terms : ∀ p ∈ w₂.primesBelow \ z₀.primesBelow,
        ((1 / 10 : ℝ) * (B / Real.log (z : ℝ))) * c_low ≤
          (wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ)) := by
      intro p hp
      have hp_mem := Finset.mem_sdiff.mp hp
      have hp_lt_w₂ : p < w₂ := (Nat.mem_primesBelow.mp hp_mem.1).1
      have hp_prime := (Nat.mem_primesBelow.mp hp_mem.1).2
      have hp_ge_z₀ : z₀ ≤ p := by
        by_contra hlt
        exact hp_mem.2 (Nat.mem_primesBelow.mpr ⟨lt_of_not_ge hlt, hp_prime⟩)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
      have hp_lt_D11 : (p : ℝ) < D ^ (1 / 11 : ℝ) :=
        (by exact_mod_cast hp_lt_w₂ : (p : ℝ) < (w₂ : ℝ)).trans_le (Nat.floor_le (by positivity))
      have hlogp_lt : Real.log (p : ℝ) < (1 / 11 : ℝ) * Real.log D := by
        calc Real.log (p : ℝ) < Real.log (D ^ (1 / 11 : ℝ)) :=
              Real.log_lt_log hp_pos hp_lt_D11
          _ = (1 / 11 : ℝ) * Real.log D := Real.log_rpow hD_pos _
      have hsp_gt11 : 11 < Real.log D / Real.log (p : ℝ) := by
        rw [lt_div_iff₀ hlogp_pos]; linarith
      have hsp_le13 : Real.log D / Real.log (p : ℝ) ≤ 13 := by
        have hlogp_ge : Real.log (z₀ : ℝ) ≤ Real.log (p : ℝ) :=
          Real.log_le_log hz₀_pos (by exact_mod_cast hp_ge_z₀)
        exact (div_le_div_of_nonneg_left hlogD_pos.le hlogz₀_pos hlogp_ge).trans hs₀_le13
      have hg_lb : c_low ≤ g (Real.log D / Real.log (p : ℝ)) := by
        dsimp [g, c_low]
        rw [one_sub_riPhiLower_eq_of_four_le (by linarith)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      have hw_lb : (1 / 10 : ℝ) * (B / Real.log (z : ℝ)) ≤ wDamp B z - wDamp B p := by
        have h1 : wDamp B z - wDamp B p = B * (1 / Real.log (p : ℝ) - 1 / Real.log (z : ℝ)) := by
          dsimp [wDamp]; ring
        rw [h1]
        have h_11_logD : 11 / Real.log D ≤ 1 / Real.log (p : ℝ) := by
          rw [div_le_div_iff₀ hlogD_pos hlogp_pos]; linarith
        have h_10_logz : (11 / 10 : ℝ) / Real.log (z : ℝ) ≤ 11 / Real.log D := by
          rw [div_le_div_iff₀ hlogz_pos hlogD_pos]
          have h1' : Real.log D < 10 * Real.log (z : ℝ) := (div_lt_iff₀ hlogz_pos).mp hs10
          linarith
        have h_diff : (1 / 10 : ℝ) / Real.log (z : ℝ) ≤ 1 / Real.log (p : ℝ) - 1 / Real.log (z : ℝ) := by
          calc (1 / 10 : ℝ) / Real.log (z : ℝ)
              = (11 / 10 : ℝ) / Real.log (z : ℝ) - 1 / Real.log (z : ℝ) := by ring
            _ ≤ 11 / Real.log D - 1 / Real.log (z : ℝ) := sub_le_sub_right h_10_logz _
            _ ≤ 1 / Real.log (p : ℝ) - 1 / Real.log (z : ℝ) := sub_le_sub_right h_11_logD _
        calc (1 / 10 : ℝ) * (B / Real.log (z : ℝ)) = B * ((1 / 10 : ℝ) / Real.log (z : ℝ)) := by ring
          _ ≤ B * (1 / Real.log (p : ℝ) - 1 / Real.log (z : ℝ)) := mul_le_mul_of_nonneg_left h_diff hB
      have hc_low_nn : 0 ≤ c_low := by dsimp [c_low]; positivity
      have h_b_nn : 0 ≤ (1 / 10 : ℝ) * (B / Real.log (z : ℝ)) := by positivity
      exact mul_le_mul hw_lb hg_lb hc_low_nn (h_b_nn.trans hw_lb)
    have h_sum_win :
        ((1 / 10 : ℝ) * (B / Real.log (z : ℝ)) * c_low) * (1 / (2 * s)) ≤
          ∑ p ∈ w₂.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ))) := by
      have h_s1 :
          ∑ p ∈ w₂.primesBelow \ z₀.primesBelow,
              (mertensProd p / ((p : ℝ) * mertensProd z)) *
                ((1 / 10 : ℝ) * (B / Real.log (z : ℝ)) * c_low) ≤
            ∑ p ∈ w₂.primesBelow \ z₀.primesBelow,
              (mertensProd p / ((p : ℝ) * mertensProd z)) *
                ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ))) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have h_coeff_nn : 0 ≤ mertensProd p / ((p : ℝ) * mertensProd z) :=
          div_nonneg (mertensProd_pos p).le (mul_nonneg (Nat.cast_nonneg p) (mertensProd_pos z).le)
        exact mul_le_mul_of_nonneg_left (h_win_terms p hp) h_coeff_nn
      rw [← Finset.sum_mul] at h_s1
      have h_coeff_nn : 0 ≤ (1 / 10 : ℝ) * (B / Real.log (z : ℝ)) * c_low := by
        dsimp [c_low]; positivity
      calc ((1 / 10 : ℝ) * (B / Real.log (z : ℝ)) * c_low) * (1 / (2 * s))
          ≤ ((1 / 10 : ℝ) * (B / Real.log (z : ℝ)) * c_low) *
              ∑ p ∈ w₂.primesBelow \ z₀.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z) :=
            mul_le_mul_of_nonneg_left h_win_lb h_coeff_nn
        _ = (∑ p ∈ w₂.primesBelow \ z₀.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((1 / 10 : ℝ) * (B / Real.log (z : ℝ)) * c_low) := by ring
        _ ≤ _ := h_s1
    have h_2s : 1 / 20 ≤ 1 / (2 * s) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h_sub_sum := Finset.sum_le_sum_of_subset_of_nonneg h_sub fun p hp _ ↦ h_term_nn p hp
    have h_coeff_nn : 0 ≤ (1 / 10 : ℝ) * (B / Real.log (z : ℝ)) * c_low := by
      dsimp [c_low]; positivity
    calc (c_low / 200 : ℝ) * (B / Real.log (z : ℝ))
        = ((1 / 10 : ℝ) * (B / Real.log (z : ℝ)) * c_low) * (1 / 20) := by ring
      _ ≤ ((1 / 10 : ℝ) * (B / Real.log (z : ℝ)) * c_low) * (1 / (2 * s)) :=
          mul_le_mul_of_nonneg_left h_2s h_coeff_nn
      _ ≤ _ := h_sum_win.trans h_sub_sum
  have hc_low_pos : 0 < c_low := by dsimp [c_low]; positivity
  have h_B_crushes : 10500 * C₃ ≤ (c_low / 200 : ℝ) * B := by
    have h1 : 8000000 * C₃ ≤ B * c_low := (div_le_iff₀ hc_low_pos).mp hB_ge
    linarith
  have h_cancel : K * (10500 * (C₃ / Real.log (z : ℝ))) - K * ((c_low / 200 : ℝ) * (B / Real.log (z : ℝ))) ≤ 0 := by
    have h1 : 10500 * (C₃ / Real.log (z : ℝ)) ≤ (c_low / 200 : ℝ) * (B / Real.log (z : ℝ)) := by
      calc 10500 * (C₃ / Real.log (z : ℝ)) = (10500 * C₃) / Real.log (z : ℝ) := by ring
        _ ≤ ((c_low / 200 : ℝ) * B) / Real.log (z : ℝ) :=
            div_le_div_of_nonneg_right h_B_crushes hlogz_pos.le
        _ = (c_low / 200 : ℝ) * (B / Real.log (z : ℝ)) := by ring
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left h1 hK)
  calc (mertensProd z₀ / mertensProd z) * deltaPlus D z₀ +
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaMinus (D / (p : ℝ)) p
      ≤ (mertensProd z₀ / mertensProd z) * deltaPlus D z₀ +
          (K * wDamp B z * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) -
            K * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
              (mertensProd p / ((p : ℝ) * mertensProd z)) *
                ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ)))) :=
        add_le_add le_rfl h_main_sum
    _ ≤ (K * wDamp B z * (riPhiUpper s - 1) + K * (10500 * (C₃ / Real.log (z : ℝ)))) -
          K * ((c_low / 200 : ℝ) * (B / Real.log (z : ℝ))) := by
        have h1 : K * ((c_low / 200 : ℝ) * (B / Real.log (z : ℝ))) ≤
            K * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
              (mertensProd p / ((p : ℝ) * mertensProd z)) *
                ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ))) :=
          mul_le_mul_of_nonneg_left h_part2 hK
        linarith only [h_part1, h1]
    _ ≤ K * wDamp B z * (riPhiUpper s - 1) := by linarith only [h_cancel]

private lemma lemma3_mid_minus_part1
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_nn : 0 ≤ C₃)
    {z z₀ : ℕ} (hz₀_ge2 : 2 ≤ z₀) (hz₀_lt_z : z₀ < z)
    (hlogz₀_ge_z : (2 / 13 : ℝ) * Real.log (z : ℝ) ≤ Real.log (z₀ : ℝ))
    {D : ℝ} (hD_gt1 : 1 < D)
    (hs2 : 2 ≤ Real.log D / Real.log (z : ℝ))
    (hs₀_le13 : Real.log D / Real.log (z₀ : ℝ) ≤ 13) :
    (mertensProd z₀ / mertensProd z) * (1 - riPhiLower (Real.log D / Real.log (z₀ : ℝ))) +
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
        (mertensProd p / ((p : ℝ) * mertensProd z)) *
          (riPhiUpper (Real.log D / Real.log (p : ℝ) - 1) - 1) ≤
      (1 - riPhiLower (Real.log D / Real.log (z : ℝ))) + 25000 * (C₃ / Real.log (z : ℝ)) := by
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  set s : ℝ := Real.log D / Real.log (z : ℝ)
  set s₀ : ℝ := Real.log D / Real.log (z₀ : ℝ)
  have hs_le_s₀ : s ≤ s₀ :=
    div_le_div_of_nonneg_left hlogD_pos.le hlogz₀_pos (Real.log_le_log hz₀_pos (by exact_mod_cast hz₀_lt_z.le))
  let g : ℝ → ℝ := fun t ↦ riPhiUpper (t - 1) - 1
  obtain ⟨hU_cont, hU_anti, _, _, hL_mono, _⟩ := riPhi_continuous_mono_and_range
  have hg_cont : ContinuousOn g (Set.Icc s s₀) :=
    (hU_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ show (1 : ℝ) ≤ t - 1 by linarith [ht.1, hs2]).sub continuousOn_const
  have hg_anti : AntitoneOn g (Set.Icc s s₀) := by
    intro a ha b hb hab
    dsimp [g]
    linarith [hU_anti (by linarith [ha.1, hs2] : (1 : ℝ) ≤ a - 1)
      (by linarith [hb.1, hs2] : (1 : ℝ) ≤ b - 1) (by linarith)]
  have hg_nn : ∀ t ∈ Set.Icc s s₀, 0 ≤ g t := fun t ht ↦
    (riPhiUpper_sub_one_pos (by linarith [ht.1, hs2])).le
  have h_ab :
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) ≤
        (1 / s) * (∫ t in s..s₀, g t) + (C₃ / Real.log (z : ℝ)) * g s +
          (2 * C₃ / (s * Real.log D)) * (∫ t in s..s₀, t * g t) :=
    abel_sdiff_antitone_upper hC₃ hC₃_nn hz₀_ge2 hz₀_lt_z.le hD_gt1 hg_cont hg_anti hg_nn
  have h_tail := riPhiUpper_tail_int_le hs2 hs_le_s₀
  have h_V_diff : (mertensProd z₀ / mertensProd z) * (1 - riPhiLower s₀) -
      (s₀ / s) * (1 - riPhiLower s₀) ≤ 45 * (C₃ / Real.log (z : ℝ)) * (1 - riPhiLower s) := by
    have hr := hC₃ z₀ z hz₀_ge2 hz₀_lt_z.le
    have h_s0s_eq : Real.log (z : ℝ) / Real.log (z₀ : ℝ) = s₀ / s := by
      dsimp [s, s₀]; field_simp [hlogz_pos.ne', hlogz₀_pos.ne', hlogD_pos.ne']
    rw [h_s0s_eq] at hr
    have hL_s₀_le : 1 - riPhiLower s₀ ≤ 1 - riPhiLower s := by
      linarith [hL_mono (by linarith : (2 : ℝ) ≤ s) (by linarith : (2 : ℝ) ≤ s₀) hs_le_s₀]
    have h_s0s_le : s₀ / s ≤ 13 / 2 := by rw [div_le_iff₀ (by linarith : 0 < s)]; linarith
    have h_err : C₃ / Real.log (z₀ : ℝ) ≤ (13 / 2 : ℝ) * (C₃ / Real.log (z : ℝ)) := by
      calc C₃ / Real.log (z₀ : ℝ) ≤ C₃ / ((2 / 13 : ℝ) * Real.log (z : ℝ)) :=
            div_le_div_of_nonneg_left hC₃_nn (by linarith) hlogz₀_ge_z
        _ = (13 / 2 : ℝ) * (C₃ / Real.log (z : ℝ)) := by ring
    have hL_nn : 0 ≤ 1 - riPhiLower s₀ := (one_sub_riPhiLower_pos (by linarith)).le
    have h_prod_nn : 0 ≤ (C₃ / Real.log (z : ℝ)) * (1 - riPhiLower s) :=
      mul_nonneg (by positivity) (one_sub_riPhiLower_pos (by linarith)).le
    calc (mertensProd z₀ / mertensProd z) * (1 - riPhiLower s₀) - (s₀ / s) * (1 - riPhiLower s₀)
        ≤ ((s₀ / s) * (1 + C₃ / Real.log (z₀ : ℝ))) * (1 - riPhiLower s₀) -
            (s₀ / s) * (1 - riPhiLower s₀) := by gcongr
      _ = (s₀ / s) * (C₃ / Real.log (z₀ : ℝ)) * (1 - riPhiLower s₀) := by ring
      _ ≤ (13 / 2 : ℝ) * ((13 / 2 : ℝ) * (C₃ / Real.log (z : ℝ))) * (1 - riPhiLower s) := by gcongr
      _ ≤ 45 * (C₃ / Real.log (z : ℝ)) * (1 - riPhiLower s) := by linarith
  have hL_lb_5 : ∀ t : ℝ, 2 ≤ t → t ≤ 5 → (1 / 440 : ℝ) ≤ 1 - riPhiLower t := by
    intro t ht2 ht5
    have h1 : riPhiLower t ≤ riPhiLower 5 :=
      hL_mono (show (2 : ℝ) ≤ t by linarith) (by norm_num : (2 : ℝ) ≤ 5) ht5
    have h5 : 1 - riPhiLower 5 = (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ)) := by
      have h := one_sub_riPhiLower_eq_of_four_le (by norm_num : (4 : ℝ) ≤ 5)
      norm_num at h; exact h
    have h2 : (1 / 440 : ℝ) ≤ (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ)) := by
      rw [Real.exp_neg]
      have hinv : (1 / 11 : ℝ) ≤ (Real.exp (23 / 10 : ℝ))⁻¹ := by
        rw [one_div]; exact inv_anti₀ (Real.exp_pos _) exp_23_div_10_lt.le
      linarith
    linarith
  have h_ab2 : (C₃ / Real.log (z : ℝ)) * g s ≤ 1320 * (C₃ / Real.log (z : ℝ)) * (1 - riPhiLower s) := by
    by_cases hs5 : 5 ≤ s
    · have hgs : g s = Real.exp (23 / 10 : ℝ) * (1 - riPhiLower s) := by
        dsimp [g]
        rw [riPhiUpper_sub_one_eq_of_four_le (by linarith),
          one_sub_riPhiLower_eq_of_four_le (by linarith)]
        rw [← mul_assoc, mul_comm (Real.exp (23 / 10 : ℝ)) (1 / 40 : ℝ), mul_assoc, ← Real.exp_add]
        congr 2; ring
      have hgs_le : g s ≤ 1320 * (1 - riPhiLower s) := by
        rw [hgs]
        exact mul_le_mul_of_nonneg_right (exp_23_div_10_lt.le.trans (by norm_num : (11 : ℝ) ≤ 1320))
          (one_sub_riPhiLower_pos (by linarith)).le
      calc (C₃ / Real.log (z : ℝ)) * g s
          ≤ (C₃ / Real.log (z : ℝ)) * (1320 * (1 - riPhiLower s)) := by gcongr
        _ = 1320 * (C₃ / Real.log (z : ℝ)) * (1 - riPhiLower s) := by ring
    · have hs_lt5 : s < 5 := lt_of_not_ge hs5
      have hgs_le3 : g s ≤ 3 := riPhiUpper_sub_one_le_three (by linarith)
      have hL_lb := hL_lb_5 s hs2 hs_lt5.le
      have hgs_le : g s ≤ 1320 * (1 - riPhiLower s) := by linarith
      calc (C₃ / Real.log (z : ℝ)) * g s
          ≤ (C₃ / Real.log (z : ℝ)) * (1320 * (1 - riPhiLower s)) := by gcongr
        _ = 1320 * (C₃ / Real.log (z : ℝ)) * (1 - riPhiLower s) := by ring
  have h_ab3 : (2 * C₃ / (s * Real.log D)) * ∫ t in s..s₀, t * g t ≤
      11000 * (C₃ / Real.log (z : ℝ)) * (1 - riPhiLower s) := by
    have hD_eq : Real.log D = s * Real.log (z : ℝ) := (div_mul_cancel₀ _ hlogz_pos.ne').symm
    have h_coeff : 2 * C₃ / (s * Real.log D) = (2 / s ^ 2) * (C₃ / Real.log (z : ℝ)) := by
      rw [hD_eq]; field_simp [show s ≠ 0 by linarith, hlogz_pos.ne']
    rw [h_coeff]
    by_cases hs5 : 5 ≤ s
    · have h_int_le : ∫ t in s..s₀, t * g t ≤ 63 * (1 - riPhiLower s) := by
        have h_eq : ∫ t in s..s₀, t * g t =
            ∫ t in s..s₀, t * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5))) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le hs_le_s₀] at ht
          dsimp [g]
          rw [riPhiUpper_sub_one_eq_of_four_le (by linarith [ht.1])]
          congr 3; ring
        rw [h_eq]
        have h_13 : ∫ t in s..s₀, t * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5))) ≤
            ∫ t in s..s₀, 13 * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5))) := by
          have hcont1 : Continuous (fun t : ℝ ↦ t * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5)))) :=
            continuous_id.mul (continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul (continuous_id.sub continuous_const))))
          have hcont2 : Continuous (fun t : ℝ ↦ 13 * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5)))) :=
            continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul (continuous_id.sub continuous_const))))
          refine intervalIntegral.integral_mono_on hs_le_s₀ (hcont1.intervalIntegrable _ _)
            (hcont2.intervalIntegrable _ _) fun t ht ↦ ?_
          exact mul_le_mul_of_nonneg_right (ht.2.trans hs₀_le13) (by positivity)
        have h0 := tail_zero_moment_exp_le hs_le_s₀
        have hL_eq := one_sub_riPhiLower_eq_of_four_le (by linarith : 4 ≤ s)
        have hL_nn := (one_sub_riPhiLower_pos (by linarith : (2 : ℝ) ≤ s)).le
        calc ∫ t in s..s₀, t * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5)))
            ≤ 13 * ∫ t in s..s₀, ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 5))) := by
              rw [intervalIntegral.integral_const_mul] at h_13; exact h_13
          _ ≤ 13 * ((10 / 23 : ℝ) * (Real.exp (23 / 10 : ℝ) * ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 4))))) := by
              gcongr
          _ = 13 * ((10 / 23 : ℝ) * (Real.exp (23 / 10 : ℝ) * (1 - riPhiLower s))) := by rw [← hL_eq]
          _ ≤ 13 * ((10 / 23 : ℝ) * (11 * (1 - riPhiLower s))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right exp_23_div_10_lt.le hL_nn) (by norm_num))
                (by norm_num)
          _ ≤ 63 * (1 - riPhiLower s) := by linarith only [hL_nn]
      have h2s : 2 / s ^ 2 ≤ 2 / 25 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
      have h_nn : 0 ≤ ∫ t in s..s₀, t * g t :=
        intervalIntegral.integral_nonneg hs_le_s₀ fun t ht ↦ mul_nonneg (by linarith [ht.1]) (hg_nn t ht)
      calc (2 / s ^ 2) * (C₃ / Real.log (z : ℝ)) * ∫ t in s..s₀, t * g t
          ≤ (2 / 25 : ℝ) * (C₃ / Real.log (z : ℝ)) * (63 * (1 - riPhiLower s)) := by gcongr
        _ ≤ 11000 * (C₃ / Real.log (z : ℝ)) * (1 - riPhiLower s) := by
            have h_nn2 : 0 ≤ (C₃ / Real.log (z : ℝ)) * (1 - riPhiLower s) :=
              mul_nonneg (by positivity) (one_sub_riPhiLower_pos (by linarith)).le
            linarith
    · have hs_lt5 : s < 5 := lt_of_not_ge hs5
      have hm := full_moment_upper_le hs2 hs_le_s₀
      have hL_lb := hL_lb_5 s hs2 hs_lt5.le
      have h2s : 2 / s ^ 2 ≤ 1 / 2 := by
        have h4 : (4 : ℝ) ≤ s ^ 2 := by nlinarith
        calc 2 / s ^ 2 ≤ 2 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4
          _ = 1 / 2 := by norm_num
      have h_nn : 0 ≤ ∫ t in s..s₀, t * g t :=
        intervalIntegral.integral_nonneg hs_le_s₀ fun t ht ↦ mul_nonneg (by linarith [ht.1]) (hg_nn t ht)
      calc (2 / s ^ 2) * (C₃ / Real.log (z : ℝ)) * ∫ t in s..s₀, t * g t
          ≤ (1 / 2 : ℝ) * (C₃ / Real.log (z : ℝ)) * 50 := by gcongr
        _ = 25 * (C₃ / Real.log (z : ℝ)) := by ring
        _ ≤ 25 * (C₃ / Real.log (z : ℝ)) * (440 * (1 - riPhiLower s)) := by
            have h_c_nn : 0 ≤ (C₃ / Real.log (z : ℝ)) := by positivity
            nlinarith
        _ = 11000 * (C₃ / Real.log (z : ℝ)) * (1 - riPhiLower s) := by ring
  have hL_le2 : 1 - riPhiLower s ≤ 2 := one_sub_riPhiLower_le_two (by linarith)
  have h_err_ub : 12365 * (C₃ / Real.log (z : ℝ)) * (1 - riPhiLower s) ≤
      25000 * (C₃ / Real.log (z : ℝ)) := by
    have hc_nn : 0 ≤ C₃ / Real.log (z : ℝ) := by positivity
    calc 12365 * (C₃ / Real.log (z : ℝ)) * (1 - riPhiLower s)
        ≤ 12365 * (C₃ / Real.log (z : ℝ)) * 2 := by gcongr
      _ ≤ 25000 * (C₃ / Real.log (z : ℝ)) := by linarith
  have h_main :
      (mertensProd z₀ / mertensProd z) * (1 - riPhiLower s₀) +
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) ≤
        (1 - riPhiLower s) + 12365 * (C₃ / Real.log (z : ℝ)) * (1 - riPhiLower s) := by
    linarith only [h_ab, h_tail, h_V_diff, h_ab2, h_ab3]
  exact h_main.trans (by linarith only [h_err_ub])

private lemma lemma3_mid_minus
    {C₃ B K : ℝ} (hC₃_ge1 : 1 ≤ C₃)
    (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hB_ge : 8000000 * C₃ / ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * 8)) ≤ B)
    (hK : 0 ≤ K)
    {z : ℕ} (hz_log17 : 17 * max (15 * B) (1000 * C₃) ≤ Real.log (z : ℝ))
    (ih : ∀ w : ℕ, 2 ≤ w → max (15 * B) (1000 * C₃) ≤ Real.log (w : ℝ) → w < z → ∀ D : ℝ,
      ((w : ℝ) ≤ D → deltaPlus D w ≤ K * wDamp B w * (riPhiUpper (Real.log D / Real.log (w : ℝ)) - 1)) ∧
      ((w : ℝ) ^ 2 ≤ D → deltaMinus D w ≤ K * wDamp B w * (1 - riPhiLower (Real.log D / Real.log (w : ℝ)))))
    {D : ℝ} (hz2D : (z : ℝ) ^ 2 ≤ D) (hs10 : Real.log D / Real.log (z : ℝ) < 10) :
    deltaMinus D z ≤ K * wDamp B z * (1 - riPhiLower (Real.log D / Real.log (z : ℝ))) := by
  have hB : 0 ≤ B := by
    have h1 : (0 : ℝ) < (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * 8) := by positivity
    exact le_trans (div_nonneg (mul_nonneg (by norm_num) (by linarith)) h1.le) hB_ge
  have hL_nn : 0 ≤ max (15 * B) (1000 * C₃) := le_max_of_le_left (by linarith)
  have hz_log : max (15 * B) (1000 * C₃) ≤ Real.log (z : ℝ) := by linarith
  have hz_log1 : 1000 * C₃ ≤ Real.log (z : ℝ) := (le_max_right _ _).trans hz_log
  have hz_gt1 : 1 < z := by
    by_contra h
    have hz1 : z ≤ 1 := Nat.le_of_not_lt h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz1 with rfl | rfl
    · simp only [Nat.cast_zero, Real.log_zero] at hz_log1; linarith
    · simp only [Nat.cast_one, Real.log_one] at hz_log1; linarith
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hz_ge1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith
  have hzD : (z : ℝ) ≤ D := (le_self_pow₀ hz_ge1 (by norm_num)).trans hz2D
  have hD_pos : 0 < D := lt_of_lt_of_le hz_pos hzD
  have hD_gt1 : 1 < D := lt_of_lt_of_le (by exact_mod_cast hz_gt1) hzD
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  set s : ℝ := Real.log D / Real.log (z : ℝ)
  have hs2 : 2 ≤ s := by
    rw [le_div_iff₀ hlogz_pos]
    calc 2 * Real.log (z : ℝ) = Real.log ((z : ℝ) ^ 2) := by rw [Real.log_pow]; ring
      _ ≤ Real.log D := Real.log_le_log (by positivity) hz2D
  have hlogD_ge2 : 2 * Real.log (z : ℝ) ≤ Real.log D := (le_div_iff₀ hlogz_pos).mp hs2
  have hDa11 : D ^ (1 / 11 : ℝ) ≤ (z : ℝ) := by
    have hlog_lt : Real.log (D ^ (1 / 11 : ℝ)) ≤ Real.log (z : ℝ) := by
      rw [Real.log_rpow hD_pos]
      have h1 : Real.log D < 10 * Real.log (z : ℝ) := (div_lt_iff₀ hlogz_pos).mp hs10
      linarith
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hD_pos _) hz_pos).mp hlog_lt
  obtain ⟨hw₁_ge2, _, hw₂_le_z, h_win_lb⟩ :=
    mertens_window_lower hC₃_ge1 hC₃ (by norm_num : (1 : ℝ) ≤ 11)
      (by norm_num : (11 : ℝ) + 1 ≤ 12) (by norm_num : (12 : ℝ) ≤ 12) hz_log1 hzD hDa11
  let z₀ : ℕ := ⌊D ^ (1 / 12 : ℝ)⌋₊
  let w₂ : ℕ := ⌊D ^ (1 / 11 : ℝ)⌋₊
  have hz₀_lt_z : z₀ < z := by
    have h1 : D ^ (1 / 12 : ℝ) < (z : ℝ) := by
      have hlog : Real.log (D ^ (1 / 12 : ℝ)) < Real.log (z : ℝ) := by
        rw [Real.log_rpow hD_pos]
        have h1' : Real.log D < 10 * Real.log (z : ℝ) := (div_lt_iff₀ hlogz_pos).mp hs10
        linarith
      exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos hD_pos _) hz_pos).mp hlog
    exact_mod_cast (Nat.floor_le (Real.rpow_nonneg hD_pos.le _)).trans_lt h1
  have hD_12_ge16 : 16 ≤ D ^ (1 / 12 : ℝ) := by
    have h1 : Real.log (16 : ℝ) ≤ Real.log (D ^ (1 / 12 : ℝ)) := by
      rw [Real.log_rpow hD_pos]
      have h16 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)
      linarith
    exact (Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hD_pos _)).mp h1
  have hz₀_ge16 : 16 ≤ z₀ := Nat.le_floor hD_12_ge16
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hlogz₀_bounds := log_floor_rpow_bounds hD_12_ge16
  have hlogz₀_ge : (1 / 13 : ℝ) * Real.log D ≤ Real.log (z₀ : ℝ) := by
    have h1 : 1 / (z₀ : ℝ) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hz₀_ge16)
    have hlog12 : Real.log (D ^ (1 / 12 : ℝ)) = (1 / 12 : ℝ) * Real.log D := by
      rw [Real.log_rpow hD_pos]
    linarith [hlogz₀_bounds.1]
  have hlogz₀_ge_z : (2 / 13 : ℝ) * Real.log (z : ℝ) ≤ Real.log (z₀ : ℝ) := by linarith
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := by linarith
  set s₀ : ℝ := Real.log D / Real.log (z₀ : ℝ)
  have hs₀_le13 : s₀ ≤ 13 := by rw [div_le_iff₀ hlogz₀_pos]; linarith
  have hz₀_sq_D : (z₀ : ℝ) ^ 2 ≤ D := by
    have h1 : (z₀ : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 := by gcongr
    exact h1.trans hz2D
  rw [deltaMinus_buchstab hD_gt1.le hw₁_ge2 hz₀_lt_z.le hzD]
  have hp_prep : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
      2 ≤ p ∧ p < z ∧ (p : ℝ) ≤ D / (p : ℝ) ∧
        2 ≤ Real.log D / Real.log (p : ℝ) ∧
        Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = Real.log D / Real.log (p : ℝ) - 1 := by
    intro p hp
    have hp_mem := Finset.mem_sdiff.mp hp
    have hp_lt : p < z := (Nat.mem_primesBelow.mp hp_mem.1).1
    have hp_prime := (Nat.mem_primesBelow.mp hp_mem.1).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
    have hlogp_lt : Real.log (p : ℝ) < Real.log (z : ℝ) :=
      Real.log_lt_log hp_pos (by exact_mod_cast hp_lt)
    have hp_le : (p : ℝ) ≤ D / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      have h1 : (p : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 := by gcongr
      linarith [h1.trans hz2D, show (p : ℝ) * (p : ℝ) = (p : ℝ) ^ 2 by ring]
    have hsp : 2 ≤ Real.log D / Real.log (p : ℝ) :=
      hs2.trans (div_le_div_of_nonneg_left hlogD_pos.le hlogp_pos hlogp_lt.le)
    have hdiv : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = Real.log D / Real.log (p : ℝ) - 1 := by
      rw [Real.log_div hD_pos.ne' hp_pos.ne', sub_div, div_self hlogp_pos.ne']
    exact ⟨hp_prime.two_le, hp_lt, hp_le, hsp, hdiv⟩
  let g : ℝ → ℝ := fun t ↦ riPhiUpper (t - 1) - 1
  have hlogz₀_L : max (15 * B) (1000 * C₃) ≤ Real.log (z₀ : ℝ) := by linarith
  have hlogp_L : ∀ p ∈ z.primesBelow \ z₀.primesBelow, max (15 * B) (1000 * C₃) ≤ Real.log (p : ℝ) := by
    intro p hp
    have hp_mem := Finset.mem_sdiff.mp hp
    have hp_prime := (Nat.mem_primesBelow.mp hp_mem.1).2
    have hp_ge_z₀ : z₀ ≤ p := by
      by_contra hlt
      exact hp_mem.2 (Nat.mem_primesBelow.mpr ⟨lt_of_not_ge hlt, hp_prime⟩)
    exact hlogz₀_L.trans (Real.log_le_log hz₀_pos (by exact_mod_cast hp_ge_z₀))
  have h_main_sum :
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaPlus (D / (p : ℝ)) p ≤
        K * wDamp B z * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) -
          K * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨hp2, hp_lt, hp_le, _, hdiv⟩ := hp_prep p hp
    have h_ih := (ih p hp2 (hlogp_L p hp) hp_lt (D / (p : ℝ))).1 hp_le
    rw [hdiv] at h_ih
    have h_coeff_nn : 0 ≤ mertensProd p / ((p : ℝ) * mertensProd z) :=
      div_nonneg (mertensProd_pos p).le (mul_nonneg (Nat.cast_nonneg p) (mertensProd_pos z).le)
    calc (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaPlus (D / (p : ℝ)) p
        ≤ (mertensProd p / ((p : ℝ) * mertensProd z)) *
            (K * wDamp B p * g (Real.log D / Real.log (p : ℝ))) :=
          mul_le_mul_of_nonneg_left h_ih h_coeff_nn
      _ = K * wDamp B z *
            ((mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ))) -
          K * ((mertensProd p / ((p : ℝ) * mertensProd z)) *
            ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ)))) := by
          dsimp [g]; ring
  have hw_nn : 0 ≤ wDamp B z := by
    have h15 : 15 * B ≤ Real.log (z : ℝ) := (le_max_left _ _).trans hz_log
    have h1 : B / Real.log (z : ℝ) ≤ 1 / 15 := by
      rw [div_le_div_iff₀ hlogz_pos (by norm_num)]; linarith
    dsimp [wDamp]; linarith
  have hw_le1 : wDamp B z ≤ 1 := wDamp_le_one hB (by omega)
  have hV₀z_nn : 0 ≤ mertensProd z₀ / mertensProd z :=
    div_nonneg (mertensProd_pos z₀).le (mertensProd_pos z).le
  have h_init := (ih z₀ hw₁_ge2 hlogz₀_L hz₀_lt_z D).2 hz₀_sq_D
  have hlogz₀_le_z : Real.log (z₀ : ℝ) ≤ Real.log (z : ℝ) :=
    Real.log_le_log hz₀_pos (by exact_mod_cast hz₀_lt_z.le)
  have hs₀_ge2 : 2 ≤ s₀ := by rw [le_div_iff₀ hlogz₀_pos]; linarith
  have h_init_w : deltaMinus D z₀ ≤ K * wDamp B z * (1 - riPhiLower s₀) :=
    h_init.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (wDamp_mono_prime hB hw₁_ge2 hz₀_lt_z) hK)
      (one_sub_riPhiLower_pos hs₀_ge2).le)
  have hp1 := lemma3_mid_minus_part1 (fun w z hw hwz ↦ (hC₃ w z hw hwz).2) (by linarith)
    hw₁_ge2 hz₀_lt_z hlogz₀_ge_z hD_gt1 hs2 hs₀_le13
  change (mertensProd z₀ / mertensProd z) * (1 - riPhiLower s₀) +
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
        (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) ≤
      (1 - riPhiLower s) + 25000 * (C₃ / Real.log (z : ℝ)) at hp1
  have h_part1 :
      (mertensProd z₀ / mertensProd z) * deltaMinus D z₀ +
        K * wDamp B z * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) ≤
        K * wDamp B z * (1 - riPhiLower s) + K * (25000 * (C₃ / Real.log (z : ℝ))) := by
    calc (mertensProd z₀ / mertensProd z) * deltaMinus D z₀ +
          K * wDamp B z * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ))
        ≤ (mertensProd z₀ / mertensProd z) * (K * wDamp B z * (1 - riPhiLower s₀)) +
          K * wDamp B z * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left h_init_w hV₀z_nn) le_rfl
      _ = K * wDamp B z * ((mertensProd z₀ / mertensProd z) * (1 - riPhiLower s₀) +
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ))) := by
          ring
      _ ≤ K * wDamp B z * ((1 - riPhiLower s) + 25000 * (C₃ / Real.log (z : ℝ))) := by gcongr
      _ = K * wDamp B z * (1 - riPhiLower s) + (K * wDamp B z) * (25000 * (C₃ / Real.log (z : ℝ))) := by
          ring
      _ ≤ K * wDamp B z * (1 - riPhiLower s) + K * (25000 * (C₃ / Real.log (z : ℝ))) := by
          gcongr
          exact mul_le_of_le_one_right hK hw_le1
  let c_low : ℝ := (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * 8)
  have h_part2 :
      (c_low / 200 : ℝ) * (B / Real.log (z : ℝ)) ≤
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) *
            ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ))) := by
    have h_sub : w₂.primesBelow \ z₀.primesBelow ⊆ z.primesBelow \ z₀.primesBelow := by
      intro p hp
      rw [Finset.mem_sdiff] at hp ⊢
      exact ⟨Nat.primesBelow_mono hw₂_le_z hp.1, hp.2⟩
    have h_term_nn : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
        0 ≤ (mertensProd p / ((p : ℝ) * mertensProd z)) *
          ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ))) := by
      intro p hp
      obtain ⟨hp2, hp_lt, _, hsp, _⟩ := hp_prep p hp
      have hw_diff : 0 ≤ wDamp B z - wDamp B p := sub_nonneg.mpr (wDamp_mono_prime hB hp2 hp_lt)
      have hgp : 0 ≤ g (Real.log D / Real.log (p : ℝ)) :=
        (riPhiUpper_sub_one_pos (by linarith)).le
      have hc_nn : 0 ≤ mertensProd p / ((p : ℝ) * mertensProd z) :=
        div_nonneg (mertensProd_pos p).le (mul_nonneg (Nat.cast_nonneg p) (mertensProd_pos z).le)
      exact mul_nonneg hc_nn (mul_nonneg hw_diff hgp)
    have h_win_terms : ∀ p ∈ w₂.primesBelow \ z₀.primesBelow,
        ((1 / 10 : ℝ) * (B / Real.log (z : ℝ))) * c_low ≤
          (wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ)) := by
      intro p hp
      have hp_mem := Finset.mem_sdiff.mp hp
      have hp_lt_w₂ : p < w₂ := (Nat.mem_primesBelow.mp hp_mem.1).1
      have hp_prime := (Nat.mem_primesBelow.mp hp_mem.1).2
      have hp_ge_z₀ : z₀ ≤ p := by
        by_contra hlt
        exact hp_mem.2 (Nat.mem_primesBelow.mpr ⟨lt_of_not_ge hlt, hp_prime⟩)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
      have hp_lt_D11 : (p : ℝ) < D ^ (1 / 11 : ℝ) :=
        (by exact_mod_cast hp_lt_w₂ : (p : ℝ) < (w₂ : ℝ)).trans_le (Nat.floor_le (by positivity))
      have hlogp_lt : Real.log (p : ℝ) < (1 / 11 : ℝ) * Real.log D := by
        calc Real.log (p : ℝ) < Real.log (D ^ (1 / 11 : ℝ)) :=
              Real.log_lt_log hp_pos hp_lt_D11
          _ = (1 / 11 : ℝ) * Real.log D := Real.log_rpow hD_pos _
      have hsp_gt11 : 11 < Real.log D / Real.log (p : ℝ) := by
        rw [lt_div_iff₀ hlogp_pos]; linarith
      have hsp_le13 : Real.log D / Real.log (p : ℝ) ≤ 13 := by
        have hlogp_ge : Real.log (z₀ : ℝ) ≤ Real.log (p : ℝ) :=
          Real.log_le_log hz₀_pos (by exact_mod_cast hp_ge_z₀)
        exact (div_le_div_of_nonneg_left hlogD_pos.le hlogz₀_pos hlogp_ge).trans hs₀_le13
      have hg_lb : c_low ≤ g (Real.log D / Real.log (p : ℝ)) := by
        dsimp [g, c_low]
        rw [riPhiUpper_sub_one_eq_of_four_le (by linarith)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      have hw_lb : (1 / 10 : ℝ) * (B / Real.log (z : ℝ)) ≤ wDamp B z - wDamp B p := by
        have h1 : wDamp B z - wDamp B p = B * (1 / Real.log (p : ℝ) - 1 / Real.log (z : ℝ)) := by
          dsimp [wDamp]; ring
        rw [h1]
        have h_11_logD : 11 / Real.log D ≤ 1 / Real.log (p : ℝ) := by
          rw [div_le_div_iff₀ hlogD_pos hlogp_pos]; linarith
        have h_10_logz : (11 / 10 : ℝ) / Real.log (z : ℝ) ≤ 11 / Real.log D := by
          rw [div_le_div_iff₀ hlogz_pos hlogD_pos]
          have h1' : Real.log D < 10 * Real.log (z : ℝ) := (div_lt_iff₀ hlogz_pos).mp hs10
          linarith
        have h_diff : (1 / 10 : ℝ) / Real.log (z : ℝ) ≤ 1 / Real.log (p : ℝ) - 1 / Real.log (z : ℝ) := by
          calc (1 / 10 : ℝ) / Real.log (z : ℝ)
              = (11 / 10 : ℝ) / Real.log (z : ℝ) - 1 / Real.log (z : ℝ) := by ring
            _ ≤ 11 / Real.log D - 1 / Real.log (z : ℝ) := sub_le_sub_right h_10_logz _
            _ ≤ 1 / Real.log (p : ℝ) - 1 / Real.log (z : ℝ) := sub_le_sub_right h_11_logD _
        calc (1 / 10 : ℝ) * (B / Real.log (z : ℝ)) = B * ((1 / 10 : ℝ) / Real.log (z : ℝ)) := by ring
          _ ≤ B * (1 / Real.log (p : ℝ) - 1 / Real.log (z : ℝ)) := mul_le_mul_of_nonneg_left h_diff hB
      have hc_low_nn : 0 ≤ c_low := by dsimp [c_low]; positivity
      have h_b_nn : 0 ≤ (1 / 10 : ℝ) * (B / Real.log (z : ℝ)) := by positivity
      exact mul_le_mul hw_lb hg_lb hc_low_nn (h_b_nn.trans hw_lb)
    have h_sum_win :
        ((1 / 10 : ℝ) * (B / Real.log (z : ℝ)) * c_low) * (1 / (2 * s)) ≤
          ∑ p ∈ w₂.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ))) := by
      have h_s1 :
          ∑ p ∈ w₂.primesBelow \ z₀.primesBelow,
              (mertensProd p / ((p : ℝ) * mertensProd z)) *
                ((1 / 10 : ℝ) * (B / Real.log (z : ℝ)) * c_low) ≤
            ∑ p ∈ w₂.primesBelow \ z₀.primesBelow,
              (mertensProd p / ((p : ℝ) * mertensProd z)) *
                ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ))) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have h_coeff_nn : 0 ≤ mertensProd p / ((p : ℝ) * mertensProd z) :=
          div_nonneg (mertensProd_pos p).le (mul_nonneg (Nat.cast_nonneg p) (mertensProd_pos z).le)
        exact mul_le_mul_of_nonneg_left (h_win_terms p hp) h_coeff_nn
      rw [← Finset.sum_mul] at h_s1
      have h_coeff_nn : 0 ≤ (1 / 10 : ℝ) * (B / Real.log (z : ℝ)) * c_low := by
        dsimp [c_low]; positivity
      calc ((1 / 10 : ℝ) * (B / Real.log (z : ℝ)) * c_low) * (1 / (2 * s))
          ≤ ((1 / 10 : ℝ) * (B / Real.log (z : ℝ)) * c_low) *
              ∑ p ∈ w₂.primesBelow \ z₀.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z) :=
            mul_le_mul_of_nonneg_left h_win_lb h_coeff_nn
        _ = (∑ p ∈ w₂.primesBelow \ z₀.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((1 / 10 : ℝ) * (B / Real.log (z : ℝ)) * c_low) := by ring
        _ ≤ _ := h_s1
    have h_2s : 1 / 20 ≤ 1 / (2 * s) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h_sub_sum := Finset.sum_le_sum_of_subset_of_nonneg h_sub fun p hp _ ↦ h_term_nn p hp
    have h_coeff_nn : 0 ≤ (1 / 10 : ℝ) * (B / Real.log (z : ℝ)) * c_low := by
      dsimp [c_low]; positivity
    calc (c_low / 200 : ℝ) * (B / Real.log (z : ℝ))
        = ((1 / 10 : ℝ) * (B / Real.log (z : ℝ)) * c_low) * (1 / 20) := by ring
      _ ≤ ((1 / 10 : ℝ) * (B / Real.log (z : ℝ)) * c_low) * (1 / (2 * s)) :=
          mul_le_mul_of_nonneg_left h_2s h_coeff_nn
      _ ≤ _ := h_sum_win.trans h_sub_sum
  have hc_low_pos : 0 < c_low := by dsimp [c_low]; positivity
  have h_B_crushes : 25000 * C₃ ≤ (c_low / 200 : ℝ) * B := by
    have h1 : 8000000 * C₃ ≤ B * c_low := (div_le_iff₀ hc_low_pos).mp hB_ge
    linarith
  have h_cancel : K * (25000 * (C₃ / Real.log (z : ℝ))) - K * ((c_low / 200 : ℝ) * (B / Real.log (z : ℝ))) ≤ 0 := by
    have h1 : 25000 * (C₃ / Real.log (z : ℝ)) ≤ (c_low / 200 : ℝ) * (B / Real.log (z : ℝ)) := by
      calc 25000 * (C₃ / Real.log (z : ℝ)) = (25000 * C₃) / Real.log (z : ℝ) := by ring
        _ ≤ ((c_low / 200 : ℝ) * B) / Real.log (z : ℝ) :=
            div_le_div_of_nonneg_right h_B_crushes hlogz_pos.le
        _ = (c_low / 200 : ℝ) * (B / Real.log (z : ℝ)) := by ring
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left h1 hK)
  calc (mertensProd z₀ / mertensProd z) * deltaMinus D z₀ +
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaPlus (D / (p : ℝ)) p
      ≤ (mertensProd z₀ / mertensProd z) * deltaMinus D z₀ +
          (K * wDamp B z * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) -
            K * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
              (mertensProd p / ((p : ℝ) * mertensProd z)) *
                ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ)))) :=
        add_le_add le_rfl h_main_sum
    _ ≤ (K * wDamp B z * (1 - riPhiLower s) + K * (25000 * (C₃ / Real.log (z : ℝ)))) -
          K * ((c_low / 200 : ℝ) * (B / Real.log (z : ℝ))) := by
        have h1 : K * ((c_low / 200 : ℝ) * (B / Real.log (z : ℝ))) ≤
            K * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
              (mertensProd p / ((p : ℝ) * mertensProd z)) *
                ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ))) :=
          mul_le_mul_of_nonneg_left h_part2 hK
        linarith only [h_part1, h1]
    _ ≤ K * wDamp B z * (1 - riPhiLower s) := by linarith only [h_cancel]

private lemma lemma3_low_plus_part1
    {C₃ : ℝ} (_hC₃_ge1 : 1 ≤ C₃)
    (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    {z z₀ z₂ : ℕ} (hz_log : 1000 * C₃ ≤ Real.log (z : ℝ))
    (hz₀_ge2 : 2 ≤ z₀) (hz₀_le_z₂ : z₀ ≤ z₂) (hz₂_lt_z : z₂ < z)
    (hlogz₀_ge_z : (1 / 16 : ℝ) * Real.log (z : ℝ) ≤ Real.log (z₀ : ℝ))
    (hlogz₂_ge_z : (1 / 4 : ℝ) * Real.log (z : ℝ) ≤ Real.log (z₂ : ℝ))
    {D : ℝ} (hD_gt1 : 1 < D) (hzD : (z : ℝ) ≤ D)
    (hs₂_ge3 : 3 ≤ Real.log D / Real.log (z₂ : ℝ))
    (hs₂_le4 : Real.log D / Real.log (z₂ : ℝ) ≤ 4)
    (hs₀_le13 : Real.log D / Real.log (z₀ : ℝ) ≤ 13) :
    (mertensProd z₀ / mertensProd z) * (riPhiUpper (Real.log D / Real.log (z₀ : ℝ)) - 1) +
      ∑ p ∈ z₂.primesBelow \ z₀.primesBelow,
        (mertensProd p / ((p : ℝ) * mertensProd z)) *
          (1 - riPhiLower (Real.log D / Real.log (p : ℝ) - 1)) ≤
      (riM - 3) / (Real.log D / Real.log (z : ℝ)) + 1000 * (C₃ / Real.log (z : ℝ)) := by
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hz₂_pos : (0 : ℝ) < (z₂ : ℝ) := by exact_mod_cast (by omega : 0 < z₂)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hlogz₂_pos : 0 < Real.log (z₂ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₂))
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  set s : ℝ := Real.log D / Real.log (z : ℝ)
  set s₂ : ℝ := Real.log D / Real.log (z₂ : ℝ)
  set s₀ : ℝ := Real.log D / Real.log (z₀ : ℝ)
  have hs_ge1 : 1 ≤ s := by
    rw [le_div_iff₀ hlogz_pos, one_mul]
    exact Real.log_le_log hz_pos hzD
  have hs_le_s₂ : s ≤ s₂ :=
    div_le_div_of_nonneg_left hlogD_pos.le hlogz₂_pos (Real.log_le_log hz₂_pos (by exact_mod_cast hz₂_lt_z.le))
  have hs₂_le_s₀ : s₂ ≤ s₀ :=
    div_le_div_of_nonneg_left hlogD_pos.le hlogz₀_pos (Real.log_le_log hz₀_pos (by exact_mod_cast hz₀_le_z₂))
  let g : ℝ → ℝ := fun t ↦ 1 - riPhiLower (t - 1)
  obtain ⟨_, _, _, hL_cont, hL_mono, _⟩ := riPhi_continuous_mono_and_range
  have hg_cont : ContinuousOn g (Set.Icc s₂ s₀) :=
    continuousOn_const.sub (hL_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ show (2 : ℝ) ≤ t - 1 by linarith [ht.1, hs₂_ge3])
  have hg_anti : AntitoneOn g (Set.Icc s₂ s₀) := by
    intro a ha b hb hab
    dsimp [g]
    linarith [hL_mono (by linarith [ha.1, hs₂_ge3] : (2 : ℝ) ≤ a - 1)
      (by linarith [hb.1, hs₂_ge3] : (2 : ℝ) ≤ b - 1) (by linarith)]
  have hg_nn : ∀ t ∈ Set.Icc s₂ s₀, 0 ≤ g t := fun t ht ↦
    (one_sub_riPhiLower_pos (by linarith [ht.1, hs₂_ge3])).le
  have hC₃_nn : 0 ≤ C₃ := by linarith
  have h_ab :
      ∑ p ∈ z₂.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z₂)) * g (Real.log D / Real.log (p : ℝ)) ≤
        (1 / s₂) * (∫ t in s₂..s₀, g t) + (C₃ / Real.log (z₂ : ℝ)) * g s₂ +
          (2 * C₃ / (s₂ * Real.log D)) * (∫ t in s₂..s₀, t * g t) :=
    abel_sdiff_antitone_upper (fun w z hw hwz ↦ (hC₃ w z hw hwz).2) hC₃_nn hz₀_ge2 hz₀_le_z₂
      hD_gt1 hg_cont hg_anti hg_nn
  have h_tail := riPhi_tail_int_le hs₂_ge3 hs₂_le_s₀
  have h_sum_fact :
      ∑ p ∈ z₂.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) =
        (mertensProd z₂ / mertensProd z) * ∑ p ∈ z₂.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z₂)) * g (Real.log D / Real.log (p : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hVz₂ : mertensProd z₂ ≠ 0 := (mertensProd_pos z₂).ne'
    have hVz : mertensProd z ≠ 0 := (mertensProd_pos z).ne'
    field_simp [hVz₂, hVz]
  have hVz₂_nn : 0 ≤ mertensProd z₂ / mertensProd z :=
    div_nonneg (mertensProd_pos z₂).le (mertensProd_pos z).le
  have h_s2s_eq : Real.log (z : ℝ) / Real.log (z₂ : ℝ) = s₂ / s := by
    dsimp [s, s₂]; field_simp [hlogz_pos.ne', hlogz₂_pos.ne', hlogD_pos.ne']
  have h_s0s_eq : Real.log (z : ℝ) / Real.log (z₀ : ℝ) = s₀ / s := by
    dsimp [s, s₀]; field_simp [hlogz_pos.ne', hlogz₀_pos.ne', hlogD_pos.ne']
  have h_cz₂ : C₃ / Real.log (z₂ : ℝ) ≤ 4 * (C₃ / Real.log (z : ℝ)) := by
    calc C₃ / Real.log (z₂ : ℝ) ≤ C₃ / ((1 / 4 : ℝ) * Real.log (z : ℝ)) :=
          div_le_div_of_nonneg_left hC₃_nn (by linarith) hlogz₂_ge_z
      _ = 4 * (C₃ / Real.log (z : ℝ)) := by ring
  have h_cz₀ : C₃ / Real.log (z₀ : ℝ) ≤ 16 * (C₃ / Real.log (z : ℝ)) := by
    calc C₃ / Real.log (z₀ : ℝ) ≤ C₃ / ((1 / 16 : ℝ) * Real.log (z : ℝ)) :=
          div_le_div_of_nonneg_left hC₃_nn (by linarith) hlogz₀_ge_z
      _ = 16 * (C₃ / Real.log (z : ℝ)) := by ring
  have hVz₂_ub5 : mertensProd z₂ / mertensProd z ≤ 5 := by
    have hr := (hC₃ z₂ z (hz₀_ge2.trans hz₀_le_z₂) hz₂_lt_z.le).2
    rw [h_s2s_eq] at hr
    have h_s2s_le4 : s₂ / s ≤ 4 := by
      have : s₂ / s ≤ s₂ / 1 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hs_ge1
      linarith
    have h_err : 1 + C₃ / Real.log (z₂ : ℝ) ≤ 5 / 4 := by
      have h1 : C₃ / Real.log (z : ℝ) ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ hlogz_pos (by norm_num)]; linarith
      linarith [h_cz₂]
    calc mertensProd z₂ / mertensProd z
        ≤ (s₂ / s) * (1 + C₃ / Real.log (z₂ : ℝ)) := hr
      _ ≤ 4 * (5 / 4) := by gcongr
      _ = 5 := by norm_num
  have h_main1 : (mertensProd z₂ / mertensProd z) * (riPhiUpper s₂ - 1) ≤
      (riM - 3) / s + 48 * (C₃ / Real.log (z : ℝ)) := by
    have hr := (hC₃ z₂ z (hz₀_ge2.trans hz₀_le_z₂) hz₂_lt_z.le).2
    rw [h_s2s_eq] at hr
    have hU2_nn : 0 ≤ riPhiUpper s₂ - 1 := (riPhiUpper_sub_one_pos (by linarith)).le
    have hU2_le3 : riPhiUpper s₂ - 1 ≤ 3 := riPhiUpper_sub_one_le_three (by linarith)
    have hm := mul_riPhiUpper_sub_one_le hs₂_ge3
    have h1 : (s₂ / s) * (riPhiUpper s₂ - 1) ≤ (riM - 3) / s := by
      rw [show (s₂ / s) * (riPhiUpper s₂ - 1) = (s₂ * (riPhiUpper s₂ - 1)) / s by ring]
      exact div_le_div_of_nonneg_right hm (by linarith)
    have h2 : (s₂ / s) * (C₃ / Real.log (z₂ : ℝ)) * (riPhiUpper s₂ - 1) ≤
        48 * (C₃ / Real.log (z : ℝ)) := by
      have h_s2s_le4 : s₂ / s ≤ 4 := by
        have : s₂ / s ≤ s₂ / 1 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hs_ge1
        linarith
      calc (s₂ / s) * (C₃ / Real.log (z₂ : ℝ)) * (riPhiUpper s₂ - 1)
          ≤ 4 * (4 * (C₃ / Real.log (z : ℝ))) * 3 := by gcongr
        _ = 48 * (C₃ / Real.log (z : ℝ)) := by ring
    calc (mertensProd z₂ / mertensProd z) * (riPhiUpper s₂ - 1)
        ≤ ((s₂ / s) * (1 + C₃ / Real.log (z₂ : ℝ))) * (riPhiUpper s₂ - 1) := by gcongr
      _ = (s₂ / s) * (riPhiUpper s₂ - 1) + (s₂ / s) * (C₃ / Real.log (z₂ : ℝ)) * (riPhiUpper s₂ - 1) := by
          ring
      _ ≤ (riM - 3) / s + 48 * (C₃ / Real.log (z : ℝ)) := add_le_add h1 h2
  have h_s0_diff :
      (mertensProd z₀ / mertensProd z) * (riPhiUpper s₀ - 1) -
        (mertensProd z₂ / mertensProd z) * ((s₀ / s₂) * (riPhiUpper s₀ - 1)) ≤
      780 * (C₃ / Real.log (z : ℝ)) := by
    have hr0 := (hC₃ z₀ z hz₀_ge2 (hz₀_le_z₂.trans hz₂_lt_z.le)).2
    have hr2 := (hC₃ z₂ z (hz₀_ge2.trans hz₀_le_z₂) hz₂_lt_z.le).1
    rw [h_s0s_eq] at hr0
    rw [h_s2s_eq] at hr2
    have hU0_nn : 0 ≤ riPhiUpper s₀ - 1 := (riPhiUpper_sub_one_pos (by linarith)).le
    have hU0_le3 : riPhiUpper s₀ - 1 ≤ 3 := riPhiUpper_sub_one_le_three (by linarith)
    have h_coeff_diff :
        mertensProd z₀ / mertensProd z - (mertensProd z₂ / mertensProd z) * (s₀ / s₂) ≤
          (s₀ / s) * (C₃ / Real.log (z₀ : ℝ) + C₃ / Real.log (z₂ : ℝ)) := by
      have h_mul : (s₂ / s) * (1 - C₃ / Real.log (z₂ : ℝ)) * (s₀ / s₂) ≤
          (mertensProd z₂ / mertensProd z) * (s₀ / s₂) :=
        mul_le_mul_of_nonneg_right hr2 (by positivity)
      have h_simp : (s₂ / s) * (1 - C₃ / Real.log (z₂ : ℝ)) * (s₀ / s₂) =
          (s₀ / s) * (1 - C₃ / Real.log (z₂ : ℝ)) := by
        field_simp [show s₂ ≠ 0 by linarith, show s ≠ 0 by linarith]
      rw [h_simp] at h_mul
      linarith [hr0, h_mul]
    have h_s0s_le13 : s₀ / s ≤ 13 := by
      have : s₀ / s ≤ s₀ / 1 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hs_ge1
      linarith
    have h_sum_err : C₃ / Real.log (z₀ : ℝ) + C₃ / Real.log (z₂ : ℝ) ≤ 20 * (C₃ / Real.log (z : ℝ)) := by
      linarith [h_cz₀, h_cz₂]
    calc (mertensProd z₀ / mertensProd z) * (riPhiUpper s₀ - 1) -
          (mertensProd z₂ / mertensProd z) * ((s₀ / s₂) * (riPhiUpper s₀ - 1))
        = (mertensProd z₀ / mertensProd z - (mertensProd z₂ / mertensProd z) * (s₀ / s₂)) *
            (riPhiUpper s₀ - 1) := by ring
      _ ≤ ((s₀ / s) * (C₃ / Real.log (z₀ : ℝ) + C₃ / Real.log (z₂ : ℝ))) * (riPhiUpper s₀ - 1) :=
          mul_le_mul_of_nonneg_right h_coeff_diff hU0_nn
      _ ≤ (13 * (20 * (C₃ / Real.log (z : ℝ)))) * 3 := by gcongr
      _ = 780 * (C₃ / Real.log (z : ℝ)) := by ring
  have h_err2 : (mertensProd z₂ / mertensProd z) * ((C₃ / Real.log (z₂ : ℝ)) * g s₂) ≤
      40 * (C₃ / Real.log (z : ℝ)) := by
    have hgs2_le2 : g s₂ ≤ 2 := one_sub_riPhiLower_le_two (by linarith)
    have hgs2_nn : 0 ≤ g s₂ := (one_sub_riPhiLower_pos (by linarith)).le
    calc (mertensProd z₂ / mertensProd z) * ((C₃ / Real.log (z₂ : ℝ)) * g s₂)
        ≤ 5 * ((4 * (C₃ / Real.log (z : ℝ))) * 2) := by gcongr
      _ = 40 * (C₃ / Real.log (z : ℝ)) := by ring
  have h_err3 : (mertensProd z₂ / mertensProd z) *
      ((2 * C₃ / (s₂ * Real.log D)) * ∫ t in s₂..s₀, t * g t) ≤ 85 * (C₃ / Real.log (z : ℝ)) := by
    have hm := full_moment_lower_le hs₂_ge3 hs₂_le_s₀
    have h_int_nn : 0 ≤ ∫ t in s₂..s₀, t * g t :=
      intervalIntegral.integral_nonneg hs₂_le_s₀ fun t ht ↦ mul_nonneg (by linarith [ht.1]) (hg_nn t ht)
    have hlogz_le_D : Real.log (z : ℝ) ≤ Real.log D := Real.log_le_log hz_pos hzD
    have h_coeff : 2 * C₃ / (s₂ * Real.log D) ≤ (2 / 3 : ℝ) * (C₃ / Real.log (z : ℝ)) := by
      have hs₂_nn : 0 ≤ s₂ := by linarith
      have h1 : 3 * Real.log (z : ℝ) ≤ s₂ * Real.log D :=
        mul_le_mul hs₂_ge3 hlogz_le_D hlogz_pos.le hs₂_nn
      rw [show (2 / 3 : ℝ) * (C₃ / Real.log (z : ℝ)) = (2 * C₃) / (3 * Real.log (z : ℝ)) by ring]
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) h1
    calc (mertensProd z₂ / mertensProd z) * ((2 * C₃ / (s₂ * Real.log D)) * ∫ t in s₂..s₀, t * g t)
        ≤ 5 * (((2 / 3 : ℝ) * (C₃ / Real.log (z : ℝ))) * 25) := by gcongr
      _ = (250 / 3 : ℝ) * (C₃ / Real.log (z : ℝ)) := by ring
      _ ≤ 85 * (C₃ / Real.log (z : ℝ)) := by
          have hc_nn : 0 ≤ C₃ / Real.log (z : ℝ) := by positivity
          linarith
  have h_combine :
      (mertensProd z₀ / mertensProd z) * (riPhiUpper s₀ - 1) +
        (mertensProd z₂ / mertensProd z) * ∑ p ∈ z₂.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z₂)) * g (Real.log D / Real.log (p : ℝ)) ≤
      (mertensProd z₀ / mertensProd z) * (riPhiUpper s₀ - 1) -
        (mertensProd z₂ / mertensProd z) * ((s₀ / s₂) * (riPhiUpper s₀ - 1)) +
        (mertensProd z₂ / mertensProd z) * (riPhiUpper s₂ - 1) +
        (mertensProd z₂ / mertensProd z) * ((C₃ / Real.log (z₂ : ℝ)) * g s₂) +
        (mertensProd z₂ / mertensProd z) * ((2 * C₃ / (s₂ * Real.log D)) * ∫ t in s₂..s₀, t * g t) := by
    have h1 : (mertensProd z₂ / mertensProd z) * ∑ p ∈ z₂.primesBelow \ z₀.primesBelow,
        (mertensProd p / ((p : ℝ) * mertensProd z₂)) * g (Real.log D / Real.log (p : ℝ)) ≤
        (mertensProd z₂ / mertensProd z) * (((riPhiUpper s₂ - 1) - (s₀ / s₂) * (riPhiUpper s₀ - 1)) +
          (C₃ / Real.log (z₂ : ℝ)) * g s₂ + (2 * C₃ / (s₂ * Real.log D)) * ∫ t in s₂..s₀, t * g t) :=
      mul_le_mul_of_nonneg_left (by linarith only [h_ab, h_tail]) hVz₂_nn
    have h_ring :
        (mertensProd z₂ / mertensProd z) * (((riPhiUpper s₂ - 1) - (s₀ / s₂) * (riPhiUpper s₀ - 1)) +
          (C₃ / Real.log (z₂ : ℝ)) * g s₂ + (2 * C₃ / (s₂ * Real.log D)) * ∫ t in s₂..s₀, t * g t) =
        -(mertensProd z₂ / mertensProd z) * ((s₀ / s₂) * (riPhiUpper s₀ - 1)) +
          (mertensProd z₂ / mertensProd z) * (riPhiUpper s₂ - 1) +
          (mertensProd z₂ / mertensProd z) * ((C₃ / Real.log (z₂ : ℝ)) * g s₂) +
          (mertensProd z₂ / mertensProd z) * ((2 * C₃ / (s₂ * Real.log D)) * ∫ t in s₂..s₀, t * g t) := by
      ring
    linarith only [h1, h_ring]
  rw [h_sum_fact]
  have hc_nn : 0 ≤ C₃ / Real.log (z : ℝ) := by positivity
  linarith only [h_combine, h_main1, h_s0_diff, h_err2, h_err3, hc_nn]

private lemma lemma3_low_plus_Vz2_ub
    {C₃ : ℝ} (hC₃_ge1 : 1 ≤ C₃)
    (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    {z z₂ : ℕ} (hz_log : 1000 * C₃ ≤ Real.log (z : ℝ))
    (hz₂_ge16 : 16 ≤ z₂) (hz₂_lt_z : z₂ < z)
    (hlogz₂_ge_z : (1 / 4 : ℝ) * Real.log (z : ℝ) ≤ Real.log (z₂ : ℝ))
    {D : ℝ} (hD_gt1 : 1 < D) (hzD : (z : ℝ) ≤ D)
    (hlogz₂_lb : (1 / 3 : ℝ) * Real.log D - 1 / (z₂ : ℝ) ≤ Real.log (z₂ : ℝ)) :
    mertensProd z₂ / mertensProd z ≤
      3 / (Real.log D / Real.log (z : ℝ)) + 40 * (C₃ / Real.log (z : ℝ)) := by
  have hz₂_ge2 : 2 ≤ z₂ := by omega
  have hz₂_pos : (0 : ℝ) < (z₂ : ℝ) := by exact_mod_cast (by omega : 0 < z₂)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz₂_pos : 0 < Real.log (z₂ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₂))
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  have hlogz_le_D : Real.log (z : ℝ) ≤ Real.log D := Real.log_le_log hz_pos hzD
  have hs1 : 1 ≤ Real.log D / Real.log (z : ℝ) := by
    rw [le_div_iff₀ hlogz_pos, one_mul]; exact hlogz_le_D
  set s : ℝ := Real.log D / Real.log (z : ℝ)
  have hr := hC₃ z₂ z hz₂_ge2 hz₂_lt_z.le
  have hlog_z₂_ub : Real.log (z : ℝ) / Real.log (z₂ : ℝ) ≤ 3 / s + 18 / Real.log (z : ℝ) := by
    have hx : 3 / ((z₂ : ℝ) * Real.log D) ≤ 1 / 2 := by
      have hz₂16 : (16 : ℝ) ≤ (z₂ : ℝ) := by exact_mod_cast hz₂_ge16
      have h1 : (6 : ℝ) ≤ (z₂ : ℝ) * Real.log D := by nlinarith only [hz₂16, hlogz_le_D, hz_log, hC₃_ge1]
      rw [div_le_iff₀ (mul_pos hz₂_pos hlogD_pos)]; linarith only [h1]
    have h_denom : (1 / 3 : ℝ) * Real.log D * (1 - 3 / ((z₂ : ℝ) * Real.log D)) ≤ Real.log (z₂ : ℝ) := by
      have h1 : (1 / 3 : ℝ) * Real.log D * (1 - 3 / ((z₂ : ℝ) * Real.log D)) =
          (1 / 3 : ℝ) * Real.log D - 1 / (z₂ : ℝ) := by
        field_simp [hz₂_pos.ne', hlogD_pos.ne']
      linarith only [h1, hlogz₂_lb]
    have h1x_pos : 0 < 1 - 3 / ((z₂ : ℝ) * Real.log D) := by linarith only [hx]
    have h_inv_1x : (1 - 3 / ((z₂ : ℝ) * Real.log D))⁻¹ ≤ 1 + 6 / ((z₂ : ℝ) * Real.log D) := by
      rw [inv_eq_one_div, div_le_iff₀ h1x_pos]
      have h1 : (1 + 6 / ((z₂ : ℝ) * Real.log D)) * (1 - 3 / ((z₂ : ℝ) * Real.log D)) =
          1 + (3 / ((z₂ : ℝ) * Real.log D)) * (1 - 6 / ((z₂ : ℝ) * Real.log D)) := by ring
      have h6 : 6 / ((z₂ : ℝ) * Real.log D) ≤ 1 := by
        rw [show (6 : ℝ) / ((z₂ : ℝ) * Real.log D) = 2 * (3 / ((z₂ : ℝ) * Real.log D)) by ring]
        linarith only [hx]
      have h3_nn : 0 ≤ 3 / ((z₂ : ℝ) * Real.log D) := by positivity
      have h_pos2 : 0 ≤ (3 / ((z₂ : ℝ) * Real.log D)) * (1 - 6 / ((z₂ : ℝ) * Real.log D)) :=
        mul_nonneg h3_nn (by linarith only [h6])
      linarith only [h1, h_pos2]
    have h_s_eq : Real.log (z : ℝ) / ((1 / 3 : ℝ) * Real.log D) = 3 / s := by
      dsimp [s]; field_simp [hlogz_pos.ne', hlogD_pos.ne']
    calc Real.log (z : ℝ) / Real.log (z₂ : ℝ)
        ≤ Real.log (z : ℝ) / ((1 / 3 : ℝ) * Real.log D * (1 - 3 / ((z₂ : ℝ) * Real.log D))) :=
          div_le_div_of_nonneg_left hlogz_pos.le (mul_pos (by positivity) h1x_pos) h_denom
      _ = (Real.log (z : ℝ) / ((1 / 3 : ℝ) * Real.log D)) * (1 - 3 / ((z₂ : ℝ) * Real.log D))⁻¹ := by
          rw [div_mul_eq_div_div, div_eq_mul_inv]
      _ ≤ (3 / s) * (1 + 6 / ((z₂ : ℝ) * Real.log D)) := by
          rw [h_s_eq]
          exact mul_le_mul_of_nonneg_left h_inv_1x (by positivity)
      _ = 3 / s + 18 / (s * ((z₂ : ℝ) * Real.log D)) := by ring
      _ ≤ 3 / s + 18 / Real.log (z : ℝ) := by
          have hz₂1 : (1 : ℝ) ≤ (z₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ z₂)
          have h_tmp : 1 * Real.log (z : ℝ) ≤ (z₂ : ℝ) * Real.log D :=
            mul_le_mul hz₂1 hlogz_le_D hlogz_pos.le (by positivity)
          have h_den : Real.log (z : ℝ) ≤ s * ((z₂ : ℝ) * Real.log D) := by
            calc Real.log (z : ℝ) = 1 * Real.log (z : ℝ) := (one_mul _).symm
              _ ≤ s * ((z₂ : ℝ) * Real.log D) :=
                  mul_le_mul hs1 (by linarith only [h_tmp]) (by positivity) (by positivity)
          gcongr
  have h_cz₂ : C₃ / Real.log (z₂ : ℝ) ≤ 4 * (C₃ / Real.log (z : ℝ)) := by
    calc C₃ / Real.log (z₂ : ℝ) ≤ C₃ / ((1 / 4 : ℝ) * Real.log (z : ℝ)) :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) hlogz₂_ge_z
      _ = 4 * (C₃ / Real.log (z : ℝ)) := by ring
  have h3s_le3 : 3 / s ≤ 3 := div_le_self (by norm_num) hs1
  have h18_le1 : 18 / Real.log (z : ℝ) ≤ 1 := by
    rw [div_le_one hlogz_pos]; linarith
  have hc_le : C₃ / Real.log (z : ℝ) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ hlogz_pos (by norm_num)]; linarith
  calc mertensProd z₂ / mertensProd z
      ≤ (Real.log (z : ℝ) / Real.log (z₂ : ℝ)) * (1 + C₃ / Real.log (z₂ : ℝ)) := hr
    _ ≤ (3 / s + 18 / Real.log (z : ℝ)) * (1 + 4 * (C₃ / Real.log (z : ℝ))) := by gcongr
    _ = 3 / s + 18 / Real.log (z : ℝ) + (3 / s + 18 / Real.log (z : ℝ)) * (4 * (C₃ / Real.log (z : ℝ))) := by
        ring
    _ ≤ 3 / s + 18 * (C₃ / Real.log (z : ℝ)) + 4 * (4 * (C₃ / Real.log (z : ℝ))) := by
        have h18c : 18 / Real.log (z : ℝ) ≤ 18 * (C₃ / Real.log (z : ℝ)) := by
          have : (18 : ℝ) ≤ 18 * C₃ := by linarith only [hC₃_ge1]
          calc 18 / Real.log (z : ℝ) ≤ (18 * C₃) / Real.log (z : ℝ) :=
                div_le_div_of_nonneg_right this hlogz_pos.le
            _ = 18 * (C₃ / Real.log (z : ℝ)) := by ring
        have h318 : (3 / s + 18 / Real.log (z : ℝ)) * (4 * (C₃ / Real.log (z : ℝ))) ≤
            4 * (4 * (C₃ / Real.log (z : ℝ))) := by
          have h_sum4 : 3 / s + 18 / Real.log (z : ℝ) ≤ 4 := by linarith only [h3s_le3, h18_le1]
          exact mul_le_mul_of_nonneg_right h_sum4 (by positivity)
        linarith only [h18c, h318]
    _ ≤ 3 / s + 40 * (C₃ / Real.log (z : ℝ)) := by
        have hc_nn : 0 ≤ C₃ / Real.log (z : ℝ) := by positivity
        linarith only [hc_nn]

private lemma lemma3_low_plus_core
    {C₃ B K : ℝ} (hC₃_ge1 : 1 ≤ C₃)
    (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hB_ge : 8000000 * C₃ / ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * 8)) ≤ B)
    (hK2 : 2 ≤ K)
    {z z₀ w₁ w₂ z₂ : ℕ}
    (hz_log17 : 17 * max (15 * B) (1000 * C₃) ≤ Real.log (z : ℝ))
    (ih : ∀ w : ℕ, 2 ≤ w → max (15 * B) (1000 * C₃) ≤ Real.log (w : ℝ) → w < z → ∀ D : ℝ,
      ((w : ℝ) ≤ D → deltaPlus D w ≤ K * wDamp B w * (riPhiUpper (Real.log D / Real.log (w : ℝ)) - 1)) ∧
      ((w : ℝ) ^ 2 ≤ D → deltaMinus D w ≤ K * wDamp B w * (1 - riPhiLower (Real.log D / Real.log (w : ℝ)))))
    {D : ℝ} (hzD : (z : ℝ) ≤ D) (hs3 : Real.log D / Real.log (z : ℝ) < 3)
    (hz₀_ge16 : 16 ≤ z₀) (hw₁_ge16 : 16 ≤ w₁)
    (hz₀_le_w₁ : z₀ ≤ w₁) (hw₁_le_w₂ : w₁ ≤ w₂) (hw₂_le_z₂ : w₂ ≤ z₂) (hz₂_lt_z : z₂ < z)
    (hw₂_ub : (w₂ : ℝ) ≤ D ^ (1 / 4 : ℝ))
    (hz₂_ub : (z₂ : ℝ) ≤ D ^ (1 / 3 : ℝ)) (hz₂_lb : D ^ (1 / 3 : ℝ) < (z₂ : ℝ) + 1)
    (h_win_lb : 1 / (2 * (Real.log D / Real.log (z : ℝ))) ≤
      ∑ p ∈ w₂.primesBelow \ w₁.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z))
    (hlogz₀_ge_z : (1 / 16 : ℝ) * Real.log (z : ℝ) ≤ Real.log (z₀ : ℝ))
    (hlogz₂_ge_z : (1 / 4 : ℝ) * Real.log (z : ℝ) ≤ Real.log (z₂ : ℝ))
    (hlogw₁_ge_D : (1 / 6 : ℝ) * Real.log D ≤ Real.log (w₁ : ℝ))
    (hs₀_le13 : Real.log D / Real.log (z₀ : ℝ) ≤ 13)
    (hs₂_ge3 : 3 ≤ Real.log D / Real.log (z₂ : ℝ))
    (hs₂_le4 : Real.log D / Real.log (z₂ : ℝ) ≤ 4)
    (hlog_inv_z₂ : 1 / (z₂ : ℝ) ≤ 3 / Real.log (z : ℝ))
    (hVz₂_ub : mertensProd z₂ / mertensProd z ≤ 3 / (Real.log D / Real.log (z : ℝ)) + 40 * (C₃ / Real.log (z : ℝ))) :
    deltaPlus D z ≤ K * wDamp B z * (riPhiUpper (Real.log D / Real.log (z : ℝ)) - 1) := by
  have hK : 0 ≤ K := by linarith only [hK2]
  have hB : 0 ≤ B := by
    have h1 : (0 : ℝ) < (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * 8) := by positivity
    exact le_trans (div_nonneg (mul_nonneg (by norm_num) (by linarith only [hC₃_ge1])) h1.le) hB_ge
  have hL_nn : 0 ≤ max (15 * B) (1000 * C₃) := le_max_of_le_left (by linarith only [hB])
  have hz_log : max (15 * B) (1000 * C₃) ≤ Real.log (z : ℝ) := by linarith only [hz_log17, hL_nn]
  have hz_log1 : 1000 * C₃ ≤ Real.log (z : ℝ) := (le_max_right _ _).trans hz_log
  have hz₀_le_z₂ : z₀ ≤ z₂ := hz₀_le_w₁.trans (hw₁_le_w₂.trans hw₂_le_z₂)
  have hz₀_lt_z : z₀ < z := hz₀_le_z₂.trans_lt hz₂_lt_z
  have hz₀_ge2 : 2 ≤ z₀ := by omega
  have hz₂_ge2 : 2 ≤ z₂ := by omega
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hw₁_pos : (0 : ℝ) < (w₁ : ℝ) := by exact_mod_cast (by omega : 0 < w₁)
  have hz₂_pos : (0 : ℝ) < (z₂ : ℝ) := by exact_mod_cast (by omega : 0 < z₂)
  have hz_gt1 : 1 < z := by omega
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast hz_gt1)
  have hD_pos : 0 < D := lt_of_lt_of_le hz_pos hzD
  have hD_gt1 : 1 < D := lt_of_lt_of_le (by exact_mod_cast hz_gt1) hzD
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  have hlogz_le_D : Real.log (z : ℝ) ≤ Real.log D := Real.log_le_log hz_pos hzD
  set s : ℝ := Real.log D / Real.log (z : ℝ)
  set s₀ : ℝ := Real.log D / Real.log (z₀ : ℝ)
  set s₂ : ℝ := Real.log D / Real.log (z₂ : ℝ)
  have hs1 : 1 ≤ s := by rw [le_div_iff₀ hlogz_pos, one_mul]; exact hlogz_le_D
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hlogz₂_pos : 0 < Real.log (z₂ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₂))
  have hlogz₀_L : max (15 * B) (1000 * C₃) ≤ Real.log (z₀ : ℝ) := by linarith only [hlogz₀_ge_z, hz_log17, hL_nn]
  have hz₀D : (z₀ : ℝ) ≤ D := (by exact_mod_cast hz₀_lt_z.le : (z₀ : ℝ) ≤ (z : ℝ)).trans hzD
  have h_w_ge1 : 1 ≤ K * wDamp B z := by
    have h15 : 15 * B ≤ Real.log (z : ℝ) := (le_max_left _ _).trans hz_log
    have h1 : B / Real.log (z : ℝ) ≤ 1 / 15 := by
      rw [div_le_div_iff₀ hlogz_pos (by norm_num)]; linarith only [h15]
    have hw14 : (14 / 15 : ℝ) ≤ wDamp B z := by dsimp [wDamp]; linarith only [h1]
    nlinarith only [hK2, hw14]
  rw [deltaPlus_buchstab hD_gt1.le hz₀_ge2 hz₀_lt_z.le hzD]
  have hp_cube_iff : ∀ p : ℕ, p ∈ z.primesBelow \ z₀.primesBelow →
      ((p : ℝ) ^ 3 < D → p = z₂ ∨ p ∈ z₂.primesBelow \ z₀.primesBelow) ∧
      (¬ (p : ℝ) ^ 3 < D → p ∈ z.primesBelow \ z₂.primesBelow) := by
    intro p hp
    have hp_mem := Finset.mem_sdiff.mp hp
    have hp_prime := (Nat.mem_primesBelow.mp hp_mem.1).2
    have hp_not_z₀ : p ∉ z₀.primesBelow := hp_mem.2
    constructor
    · intro hcube
      have hp_le_z₂ : p ≤ z₂ := by
        by_contra hgt
        have hz₂1 : (z₂ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hgt
        have hD13 : D ^ (1 / 3 : ℝ) < (p : ℝ) := hz₂_lb.trans_le hz₂1
        have hD_lt : D < (p : ℝ) ^ 3 := by
          calc D = (D ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
            _ < (p : ℝ) ^ 3 := pow_lt_pow_left₀ hD13 (Real.rpow_nonneg hD_pos.le _) (by norm_num)
        linarith only [hcube, hD_lt]
      rcases eq_or_lt_of_le hp_le_z₂ with rfl | hp_lt_z₂
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Nat.mem_primesBelow.mpr ⟨hp_lt_z₂, hp_prime⟩, hp_not_z₀⟩)
    · intro hncube
      have hz₂_le_p : z₂ ≤ p := by
        by_contra hlt
        have hp_lt_z₂ : p < z₂ := Nat.lt_of_not_ge hlt
        have hp_lt_D13 : (p : ℝ) < D ^ (1 / 3 : ℝ) :=
          (by exact_mod_cast hp_lt_z₂ : (p : ℝ) < (z₂ : ℝ)).trans_le hz₂_ub
        have hp_cube : (p : ℝ) ^ 3 < D := by
          calc (p : ℝ) ^ 3 < (D ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
                pow_lt_pow_left₀ hp_lt_D13 (Nat.cast_nonneg p) (by norm_num)
            _ = D := by rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
        exact hncube hp_cube
      exact Finset.mem_sdiff.mpr ⟨hp_mem.1, fun hmem ↦ (Nat.mem_primesBelow.mp hmem).1.not_ge hz₂_le_p⟩
  have h_tail_sum :
      ∑ p ∈ (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ ¬ (p : ℝ) ^ 3 < D),
          mertensProd p / ((p : ℝ) * mertensProd z) ≤
        (3 - s) / s + 40 * (C₃ / Real.log (z : ℝ)) := by
    have h_sub : (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ ¬ (p : ℝ) ^ 3 < D) ⊆
        z.primesBelow \ z₂.primesBelow := fun p hp ↦
      (hp_cube_iff p (Finset.mem_filter.mp hp).1).2 (Finset.mem_filter.mp hp).2
    have h_nn : ∀ p ∈ z.primesBelow \ z₂.primesBelow,
        0 ≤ mertensProd p / ((p : ℝ) * mertensProd z) := fun p _ ↦
      div_nonneg (mertensProd_pos p).le (mul_nonneg (Nat.cast_nonneg p) (mertensProd_pos z).le)
    have h_sum_le := Finset.sum_le_sum_of_subset_of_nonneg h_sub fun p hp _ ↦ h_nn p hp
    have h_tel :
        ∑ p ∈ z.primesBelow \ z₂.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z) =
          mertensProd z₂ / mertensProd z - 1 := by
      have ht := mertensProd_telescoping hz₂_lt_z.le
      have hVz_pos := mertensProd_pos z
      have h1 :
          ∑ p ∈ z.primesBelow \ z₂.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z) =
            (∑ p ∈ z.primesBelow \ z₂.primesBelow, (1 / (p : ℝ)) * mertensProd p) / mertensProd z := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) :=
          by exact_mod_cast (Nat.mem_primesBelow.mp (Finset.sdiff_subset hp)).2.pos
        field_simp [hp_pos.ne', hVz_pos.ne']
      rw [h1, show ∑ p ∈ z.primesBelow \ z₂.primesBelow, (1 / (p : ℝ)) * mertensProd p =
          mertensProd z₂ - mertensProd z by linarith only [ht], sub_div, div_self hVz_pos.ne']
    rw [h_tel] at h_sum_le
    have h_3s : 3 / s - 1 = (3 - s) / s := by field_simp [show s ≠ 0 by linarith only [hs1]]
    linarith only [h_sum_le, hVz₂_ub, h_3s]
  have h_filt_sub :
      (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ (p : ℝ) ^ 3 < D) ⊆
        insert z₂ (z₂.primesBelow \ z₀.primesBelow) := by
    intro p hp
    have hp_f := Finset.mem_filter.mp hp
    rcases (hp_cube_iff p hp_f.1).1 hp_f.2 with rfl | hmem
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hmem
  have h_extra_z₂ :
      (if z₂ ∈ (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ (p : ℝ) ^ 3 < D) then
        (mertensProd z₂ / ((z₂ : ℝ) * mertensProd z)) * deltaMinus (D / (z₂ : ℝ)) z₂ else 0) ≤
      K * (30 * (C₃ / Real.log (z : ℝ))) := by
    split_ifs with hz₂_mem
    · have hz₂_cube : (z₂ : ℝ) ^ 3 < D := (Finset.mem_filter.mp hz₂_mem).2
      have hz₂_sq : (z₂ : ℝ) ^ 2 ≤ D / (z₂ : ℝ) := by
        rw [le_div_iff₀ hz₂_pos, show (z₂ : ℝ) ^ 2 * (z₂ : ℝ) = (z₂ : ℝ) ^ 3 by ring]
        exact hz₂_cube.le
      have hlogz₂_L : max (15 * B) (1000 * C₃) ≤ Real.log (z₂ : ℝ) := by linarith only [hlogz₂_ge_z, hz_log17, hL_nn]
      have h_ih := (ih z₂ hz₂_ge2 hlogz₂_L hz₂_lt_z (D / (z₂ : ℝ))).2 hz₂_sq
      have hw_le1 : wDamp B z₂ ≤ 1 := wDamp_le_one hB hz₂_ge2
      have hs_z₂ : 2 ≤ Real.log (D / (z₂ : ℝ)) / Real.log (z₂ : ℝ) := by
        rw [Real.log_div hD_pos.ne' hz₂_pos.ne', sub_div, div_self hlogz₂_pos.ne']
        linarith only [hs₂_ge3]
      have hl_le2 : 1 - riPhiLower (Real.log (D / (z₂ : ℝ)) / Real.log (z₂ : ℝ)) ≤ 2 :=
        one_sub_riPhiLower_le_two hs_z₂
      have hl_nn : 0 ≤ 1 - riPhiLower (Real.log (D / (z₂ : ℝ)) / Real.log (z₂ : ℝ)) :=
        (one_sub_riPhiLower_pos hs_z₂).le
      have h_dm_le : deltaMinus (D / (z₂ : ℝ)) z₂ ≤ 2 * K := by
        calc deltaMinus (D / (z₂ : ℝ)) z₂
            ≤ K * wDamp B z₂ * (1 - riPhiLower (Real.log (D / (z₂ : ℝ)) / Real.log (z₂ : ℝ))) := h_ih
          _ ≤ K * 1 * 2 := by
              have hw_nn2 : 0 ≤ wDamp B z₂ := by
                have h15 : 15 * B ≤ Real.log (z₂ : ℝ) := (le_max_left _ _).trans hlogz₂_L
                have h2 : B / Real.log (z₂ : ℝ) ≤ 1 / 15 := by
                  rw [div_le_div_iff₀ hlogz₂_pos (by norm_num)]; linarith only [h15]
                dsimp [wDamp]; linarith only [h2]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hw_le1 hK) hl_le2 hl_nn (by positivity)
          _ = 2 * K := by ring
      have hVz₂_5 : mertensProd z₂ / mertensProd z ≤ 5 := by
        have h3s : 3 / s ≤ 3 := div_le_self (by norm_num) hs1
        have hc : C₃ / Real.log (z : ℝ) ≤ 1 / 1000 := by
          rw [div_le_div_iff₀ hlogz_pos (by norm_num)]; linarith only [hz_log1]
        linarith only [hVz₂_ub, h3s, hc]
      have h_coeff : mertensProd z₂ / ((z₂ : ℝ) * mertensProd z) ≤ 5 / (z₂ : ℝ) := by
        rw [show mertensProd z₂ / ((z₂ : ℝ) * mertensProd z) =
            (mertensProd z₂ / mertensProd z) / (z₂ : ℝ) by ring]
        exact div_le_div_of_nonneg_right hVz₂_5 hz₂_pos.le
      calc (mertensProd z₂ / ((z₂ : ℝ) * mertensProd z)) * deltaMinus (D / (z₂ : ℝ)) z₂
          ≤ (5 / (z₂ : ℝ)) * (2 * K) := by
            have hz₂_ge1 : (1 : ℝ) ≤ (z₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ z₂)
            have hD_div_ge1 : 1 ≤ D / (z₂ : ℝ) := (one_le_pow₀ hz₂_ge1).trans hz₂_sq
            have hz₂_le_div : (z₂ : ℝ) ≤ D / (z₂ : ℝ) := (le_self_pow₀ hz₂_ge1 (by norm_num)).trans hz₂_sq
            exact mul_le_mul h_coeff h_dm_le (deltaMinus_nonneg hD_div_ge1 hz₂_le_div) (by positivity)
        _ = K * (10 * (1 / (z₂ : ℝ))) := by ring
        _ ≤ K * (10 * (3 / Real.log (z : ℝ))) := by gcongr
        _ = K * (30 * (1 / Real.log (z : ℝ))) := by ring
        _ ≤ K * (30 * (C₃ / Real.log (z : ℝ))) := by
            have h1 : 1 / Real.log (z : ℝ) ≤ C₃ / Real.log (z : ℝ) :=
              div_le_div_of_nonneg_right hC₃_ge1 hlogz_pos.le
            gcongr
    · positivity
  have h_split_p3 :
      ∑ p ∈ (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ (p : ℝ) ^ 3 < D),
          (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaMinus (D / (p : ℝ)) p ≤
        (∑ p ∈ z₂.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaMinus (D / (p : ℝ)) p) +
          K * (30 * (C₃ / Real.log (z : ℝ))) := by
    have h_nn_f : ∀ p ∈ insert z₂ (z₂.primesBelow \ z₀.primesBelow),
        0 ≤ (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaMinus (D / (p : ℝ)) p := by
      intro p hp
      have hp_le_z₂ : p ≤ z₂ := by
        rcases Finset.mem_insert.mp hp with rfl | hmem
        · exact le_rfl
        · exact (Nat.mem_primesBelow.mp (Finset.sdiff_subset hmem)).1.le
      have hp_ge2 : 2 ≤ p := by
        rcases Finset.mem_insert.mp hp with rfl | hmem
        · omega
        · exact (Nat.mem_primesBelow.mp (Finset.sdiff_subset hmem)).2.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      have hp_le_D13 : (p : ℝ) ≤ D ^ (1 / 3 : ℝ) :=
        (by exact_mod_cast hp_le_z₂ : (p : ℝ) ≤ (z₂ : ℝ)).trans hz₂_ub
      have hp_cube : (p : ℝ) ^ 3 ≤ D := by
        calc (p : ℝ) ^ 3 ≤ (D ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
              pow_le_pow_left₀ hp_pos.le hp_le_D13 3
          _ = D := by rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
      have hp_sq : (p : ℝ) ^ 2 ≤ D / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos, show (p : ℝ) ^ 2 * (p : ℝ) = (p : ℝ) ^ 3 by ring]
        exact hp_cube
      have hD_div_ge1 : 1 ≤ D / (p : ℝ) := (one_le_pow₀ hp_ge1).trans hp_sq
      have hp_le_div : (p : ℝ) ≤ D / (p : ℝ) := (le_self_pow₀ hp_ge1 (by norm_num)).trans hp_sq
      exact mul_nonneg
        (div_nonneg (mertensProd_pos p).le (mul_nonneg hp_pos.le (mertensProd_pos z).le))
        (deltaMinus_nonneg hD_div_ge1 hp_le_div)
    have h_not_mem : z₂ ∉ z₂.primesBelow \ z₀.primesBelow := fun hmem ↦
      (Nat.mem_primesBelow.mp (Finset.sdiff_subset hmem)).1.ne rfl
    have h_sum1 :
        ∑ p ∈ (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ (p : ℝ) ^ 3 < D),
            (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaMinus (D / (p : ℝ)) p ≤
          (∑ p ∈ z₂.primesBelow \ z₀.primesBelow,
              (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaMinus (D / (p : ℝ)) p) +
            (if z₂ ∈ (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ (p : ℝ) ^ 3 < D) then
              (mertensProd z₂ / ((z₂ : ℝ) * mertensProd z)) * deltaMinus (D / (z₂ : ℝ)) z₂ else 0) := by
      split_ifs with hz₂_mem
      · have h_ins := Finset.sum_insert (f := fun p : ℕ ↦
            (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaMinus (D / (p : ℝ)) p) h_not_mem
        rw [add_comm, ← h_ins]
        exact Finset.sum_le_sum_of_subset_of_nonneg h_filt_sub fun p hp _ ↦ h_nn_f p hp
      · rw [add_zero]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
          fun p hp _ ↦ h_nn_f p (Finset.mem_insert_of_mem hp)
        rcases Finset.mem_insert.mp (h_filt_sub hp) with rfl | hmem
        · exact absurd hp hz₂_mem
        · exact hmem
    linarith only [h_sum1, h_extra_z₂]
  let g : ℝ → ℝ := fun t ↦ 1 - riPhiLower (t - 1)
  have hp_prep2 : ∀ p ∈ z₂.primesBelow \ z₀.primesBelow,
      2 ≤ p ∧ p < z ∧ max (15 * B) (1000 * C₃) ≤ Real.log (p : ℝ) ∧
        (p : ℝ) ^ 2 ≤ D / (p : ℝ) ∧ 3 ≤ Real.log D / Real.log (p : ℝ) ∧
        Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = Real.log D / Real.log (p : ℝ) - 1 := by
    intro p hp
    have hp_mem := Finset.mem_sdiff.mp hp
    have hp_lt_z₂ : p < z₂ := (Nat.mem_primesBelow.mp hp_mem.1).1
    have hp_prime := (Nat.mem_primesBelow.mp hp_mem.1).2
    have hp_ge_z₀ : z₀ ≤ p := by
      by_contra hlt
      exact hp_mem.2 (Nat.mem_primesBelow.mpr ⟨lt_of_not_ge hlt, hp_prime⟩)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
    have hlogp_lt : Real.log (p : ℝ) < Real.log (z₂ : ℝ) :=
      Real.log_lt_log hp_pos (by exact_mod_cast hp_lt_z₂)
    have hlogp_L := hlogz₀_L.trans
      (Real.log_le_log hz₀_pos (by exact_mod_cast hp_ge_z₀ : (z₀ : ℝ) ≤ (p : ℝ)))
    have hp_lt_D13 : (p : ℝ) < D ^ (1 / 3 : ℝ) :=
      (by exact_mod_cast hp_lt_z₂ : (p : ℝ) < (z₂ : ℝ)).trans_le hz₂_ub
    have hp_cube : (p : ℝ) ^ 3 < D := by
      calc (p : ℝ) ^ 3 < (D ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
            pow_lt_pow_left₀ hp_lt_D13 (Nat.cast_nonneg p) (by norm_num)
        _ = D := by rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
    have hp_sq : (p : ℝ) ^ 2 ≤ D / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos, show (p : ℝ) ^ 2 * (p : ℝ) = (p : ℝ) ^ 3 by ring]
      exact hp_cube.le
    have hsp : 3 ≤ Real.log D / Real.log (p : ℝ) :=
      hs₂_ge3.trans (div_le_div_of_nonneg_left hlogD_pos.le hlogp_pos hlogp_lt.le)
    have hdiv : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = Real.log D / Real.log (p : ℝ) - 1 := by
      rw [Real.log_div hD_pos.ne' hp_pos.ne', sub_div, div_self hlogp_pos.ne']
    exact ⟨hp_prime.two_le, hp_lt_z₂.trans hz₂_lt_z, hlogp_L, hp_sq, hsp, hdiv⟩
  have h_main_sum :
      ∑ p ∈ z₂.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaMinus (D / (p : ℝ)) p ≤
        K * wDamp B z * ∑ p ∈ z₂.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) -
          K * ∑ p ∈ z₂.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨hp2, hp_lt, hlogp_L, hp_sq, _, hdiv⟩ := hp_prep2 p hp
    have h_ih := (ih p hp2 hlogp_L hp_lt (D / (p : ℝ))).2 hp_sq
    rw [hdiv] at h_ih
    have h_coeff_nn : 0 ≤ mertensProd p / ((p : ℝ) * mertensProd z) :=
      div_nonneg (mertensProd_pos p).le (mul_nonneg (Nat.cast_nonneg p) (mertensProd_pos z).le)
    calc (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaMinus (D / (p : ℝ)) p
        ≤ (mertensProd p / ((p : ℝ) * mertensProd z)) *
            (K * wDamp B p * g (Real.log D / Real.log (p : ℝ))) :=
          mul_le_mul_of_nonneg_left h_ih h_coeff_nn
      _ = K * wDamp B z *
            ((mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ))) -
          K * ((mertensProd p / ((p : ℝ) * mertensProd z)) *
            ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ)))) := by
          dsimp [g]; ring
  have hw_nn : 0 ≤ wDamp B z := by
    have h15 : 15 * B ≤ Real.log (z : ℝ) := (le_max_left _ _).trans hz_log
    have h1 : B / Real.log (z : ℝ) ≤ 1 / 15 := by
      rw [div_le_div_iff₀ hlogz_pos (by norm_num)]; linarith only [h15]
    dsimp [wDamp]; linarith only [h1]
  have hw_le1 : wDamp B z ≤ 1 := wDamp_le_one hB (by omega)
  have hV₀z_nn : 0 ≤ mertensProd z₀ / mertensProd z :=
    div_nonneg (mertensProd_pos z₀).le (mertensProd_pos z).le
  have h_init := (ih z₀ hz₀_ge2 hlogz₀_L hz₀_lt_z D).1 hz₀D
  have hlogz₀_le_z : Real.log (z₀ : ℝ) ≤ Real.log (z : ℝ) :=
    Real.log_le_log hz₀_pos (by exact_mod_cast hz₀_lt_z.le)
  have hs₀_ge1 : 1 ≤ s₀ := by
    have hlog_le : Real.log (z₀ : ℝ) ≤ Real.log D := hlogz₀_le_z.trans hlogz_le_D
    rw [le_div_iff₀ hlogz₀_pos]; linarith only [hlog_le]
  have h_init_w : deltaPlus D z₀ ≤ K * wDamp B z * (riPhiUpper s₀ - 1) :=
    h_init.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (wDamp_mono_prime hB hz₀_ge2 hz₀_lt_z) hK)
      (riPhiUpper_sub_one_pos hs₀_ge1).le)
  have hp1 := lemma3_low_plus_part1 hC₃_ge1 hC₃ hz_log1 hz₀_ge2 hz₀_le_z₂ hz₂_lt_z
    hlogz₀_ge_z hlogz₂_ge_z hD_gt1 hzD hs₂_ge3 hs₂_le4 hs₀_le13
  change (mertensProd z₀ / mertensProd z) * (riPhiUpper s₀ - 1) +
      ∑ p ∈ z₂.primesBelow \ z₀.primesBelow,
        (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) ≤
      (riM - 3) / s + 1000 * (C₃ / Real.log (z : ℝ)) at hp1
  have h_part1 :
      (mertensProd z₀ / mertensProd z) * deltaPlus D z₀ +
        K * wDamp B z * ∑ p ∈ z₂.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) ≤
        K * wDamp B z * ((riM - 3) / s) + K * (1000 * (C₃ / Real.log (z : ℝ))) := by
    calc (mertensProd z₀ / mertensProd z) * deltaPlus D z₀ +
          K * wDamp B z * ∑ p ∈ z₂.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ))
        ≤ (mertensProd z₀ / mertensProd z) * (K * wDamp B z * (riPhiUpper s₀ - 1)) +
          K * wDamp B z * ∑ p ∈ z₂.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left h_init_w hV₀z_nn) le_rfl
      _ = K * wDamp B z * ((mertensProd z₀ / mertensProd z) * (riPhiUpper s₀ - 1) +
          ∑ p ∈ z₂.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ))) := by
          rw [mul_add, mul_left_comm (mertensProd z₀ / mertensProd z) (K * wDamp B z)]
      _ ≤ K * wDamp B z * ((riM - 3) / s + 1000 * (C₃ / Real.log (z : ℝ))) :=
          mul_le_mul_of_nonneg_left hp1 (mul_nonneg hK hw_nn)
      _ = K * wDamp B z * ((riM - 3) / s) + (K * wDamp B z) * (1000 * (C₃ / Real.log (z : ℝ))) :=
          mul_add _ _ _
      _ ≤ K * wDamp B z * ((riM - 3) / s) + K * (1000 * (C₃ / Real.log (z : ℝ))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK hw_le1)
            (mul_nonneg (by norm_num) (div_nonneg (by linarith only [hC₃_ge1]) hlogz_pos.le)))
  let c_low : ℝ := (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * 8)
  have h_part2 :
      (c_low / 18 : ℝ) * (B / Real.log (z : ℝ)) ≤
        ∑ p ∈ z₂.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) *
            ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ))) := by
    have h_sub : w₂.primesBelow \ w₁.primesBelow ⊆ z₂.primesBelow \ z₀.primesBelow := by
      intro p hp
      rw [Finset.mem_sdiff] at hp ⊢
      exact ⟨Nat.primesBelow_mono hw₂_le_z₂ hp.1, fun hmem ↦ hp.2 (Nat.primesBelow_mono hz₀_le_w₁ hmem)⟩
    have h_term_nn : ∀ p ∈ z₂.primesBelow \ z₀.primesBelow,
        0 ≤ (mertensProd p / ((p : ℝ) * mertensProd z)) *
          ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ))) := by
      intro p hp
      obtain ⟨hp2, hp_lt, _, _, hsp, _⟩ := hp_prep2 p hp
      have hw_diff : 0 ≤ wDamp B z - wDamp B p := sub_nonneg.mpr (wDamp_mono_prime hB hp2 hp_lt)
      have hgp : 0 ≤ g (Real.log D / Real.log (p : ℝ)) :=
        (one_sub_riPhiLower_pos (by linarith only [hsp])).le
      have hc_nn : 0 ≤ mertensProd p / ((p : ℝ) * mertensProd z) :=
        div_nonneg (mertensProd_pos p).le (mul_nonneg (Nat.cast_nonneg p) (mertensProd_pos z).le)
      exact mul_nonneg hc_nn (mul_nonneg hw_diff hgp)
    have h_win_terms : ∀ p ∈ w₂.primesBelow \ w₁.primesBelow,
        ((1 / 3 : ℝ) * (B / Real.log (z : ℝ))) * c_low ≤
          (wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ)) := by
      intro p hp
      have hp_mem := Finset.mem_sdiff.mp hp
      have hp_lt_w₂ : p < w₂ := (Nat.mem_primesBelow.mp hp_mem.1).1
      have hp_prime := (Nat.mem_primesBelow.mp hp_mem.1).2
      have hp_ge_w₁ : w₁ ≤ p := by
        by_contra hlt
        exact hp_mem.2 (Nat.mem_primesBelow.mpr ⟨lt_of_not_ge hlt, hp_prime⟩)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
      have hp_lt_D4 : (p : ℝ) < D ^ (1 / 4 : ℝ) :=
        (by exact_mod_cast hp_lt_w₂ : (p : ℝ) < (w₂ : ℝ)).trans_le hw₂_ub
      have hlogp_lt : Real.log (p : ℝ) < (1 / 4 : ℝ) * Real.log D := by
        calc Real.log (p : ℝ) < Real.log (D ^ (1 / 4 : ℝ)) :=
              Real.log_lt_log hp_pos hp_lt_D4
          _ = (1 / 4 : ℝ) * Real.log D := Real.log_rpow hD_pos _
      have hsp_gt4 : 4 < Real.log D / Real.log (p : ℝ) := by
        rw [lt_div_iff₀ hlogp_pos]; linarith only [hlogp_lt]
      have hlogw₁_pos : 0 < Real.log (w₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < w₁))
      have hsp_le6 : Real.log D / Real.log (p : ℝ) ≤ 6 := by
        have hlogp_ge : Real.log (w₁ : ℝ) ≤ Real.log (p : ℝ) :=
          Real.log_le_log hw₁_pos (by exact_mod_cast hp_ge_w₁)
        rw [div_le_iff₀ hlogp_pos]; linarith only [hlogp_ge, hlogw₁_ge_D]
      have hg_lb : c_low ≤ g (Real.log D / Real.log (p : ℝ)) := by
        dsimp [g, c_low]
        have hL_mono := riPhi_continuous_mono_and_range.2.2.2.2.1
        have h_mono_5 : riPhiLower (Real.log D / Real.log (p : ℝ) - 1) ≤ riPhiLower 5 :=
          hL_mono (show (2 : ℝ) ≤ Real.log D / Real.log (p : ℝ) - 1 by linarith only [hsp_gt4])
            (show (2 : ℝ) ≤ (5 : ℝ) by norm_num) (by linarith only [hsp_le6])
        have h5_eq : 1 - riPhiLower 5 = (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (5 - 4)) :=
          one_sub_riPhiLower_eq_of_four_le (by norm_num)
        calc (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * 8)
            ≤ (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (5 - 4)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (by norm_num)
          _ = 1 - riPhiLower 5 := h5_eq.symm
          _ ≤ 1 - riPhiLower (Real.log D / Real.log (p : ℝ) - 1) := sub_le_sub_left h_mono_5 1
      have hw_lb : (1 / 3 : ℝ) * (B / Real.log (z : ℝ)) ≤ wDamp B z - wDamp B p := by
        have h1 : wDamp B z - wDamp B p = B * (1 / Real.log (p : ℝ) - 1 / Real.log (z : ℝ)) := by
          dsimp [wDamp]; ring
        rw [h1]
        have h_4_logD : 4 / Real.log D ≤ 1 / Real.log (p : ℝ) := by
          rw [div_le_div_iff₀ hlogD_pos hlogp_pos]; linarith only [hlogp_lt]
        have h_43_logz : (4 / 3 : ℝ) / Real.log (z : ℝ) ≤ 4 / Real.log D := by
          rw [div_le_div_iff₀ hlogz_pos hlogD_pos]
          have h1' : Real.log D < 3 * Real.log (z : ℝ) := (div_lt_iff₀ hlogz_pos).mp hs3
          linarith only [h1']
        have h_diff : (1 / 3 : ℝ) / Real.log (z : ℝ) ≤ 1 / Real.log (p : ℝ) - 1 / Real.log (z : ℝ) := by
          calc (1 / 3 : ℝ) / Real.log (z : ℝ)
              = (4 / 3 : ℝ) / Real.log (z : ℝ) - 1 / Real.log (z : ℝ) := by ring
            _ ≤ 4 / Real.log D - 1 / Real.log (z : ℝ) := sub_le_sub_right h_43_logz _
            _ ≤ 1 / Real.log (p : ℝ) - 1 / Real.log (z : ℝ) := sub_le_sub_right h_4_logD _
        calc (1 / 3 : ℝ) * (B / Real.log (z : ℝ)) = B * ((1 / 3 : ℝ) / Real.log (z : ℝ)) := by ring
          _ ≤ B * (1 / Real.log (p : ℝ) - 1 / Real.log (z : ℝ)) := mul_le_mul_of_nonneg_left h_diff hB
      have hc_low_nn : 0 ≤ c_low := by dsimp [c_low]; positivity
      have h_b_nn : 0 ≤ (1 / 3 : ℝ) * (B / Real.log (z : ℝ)) := by positivity
      exact mul_le_mul hw_lb hg_lb hc_low_nn (h_b_nn.trans hw_lb)
    have h_sum_win :
        ((1 / 3 : ℝ) * (B / Real.log (z : ℝ)) * c_low) * (1 / (2 * s)) ≤
          ∑ p ∈ w₂.primesBelow \ w₁.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ))) := by
      have h_s1 :
          ∑ p ∈ w₂.primesBelow \ w₁.primesBelow,
              (mertensProd p / ((p : ℝ) * mertensProd z)) *
                ((1 / 3 : ℝ) * (B / Real.log (z : ℝ)) * c_low) ≤
            ∑ p ∈ w₂.primesBelow \ w₁.primesBelow,
              (mertensProd p / ((p : ℝ) * mertensProd z)) *
                ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ))) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have h_coeff_nn : 0 ≤ mertensProd p / ((p : ℝ) * mertensProd z) :=
          div_nonneg (mertensProd_pos p).le (mul_nonneg (Nat.cast_nonneg p) (mertensProd_pos z).le)
        exact mul_le_mul_of_nonneg_left (h_win_terms p hp) h_coeff_nn
      rw [← Finset.sum_mul] at h_s1
      have h_coeff_nn : 0 ≤ (1 / 3 : ℝ) * (B / Real.log (z : ℝ)) * c_low := by
        dsimp [c_low]; positivity
      calc ((1 / 3 : ℝ) * (B / Real.log (z : ℝ)) * c_low) * (1 / (2 * s))
          ≤ ((1 / 3 : ℝ) * (B / Real.log (z : ℝ)) * c_low) *
              ∑ p ∈ w₂.primesBelow \ w₁.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z) :=
            mul_le_mul_of_nonneg_left h_win_lb h_coeff_nn
        _ = (∑ p ∈ w₂.primesBelow \ w₁.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((1 / 3 : ℝ) * (B / Real.log (z : ℝ)) * c_low) := by ring
        _ ≤ _ := h_s1
    have h_2s : 1 / 6 ≤ 1 / (2 * s) :=
      one_div_le_one_div_of_le (by linarith only [hs1]) (by linarith only [hs3])
    have h_sub_sum := Finset.sum_le_sum_of_subset_of_nonneg h_sub fun p hp _ ↦ h_term_nn p hp
    have h_coeff_nn : 0 ≤ (1 / 3 : ℝ) * (B / Real.log (z : ℝ)) * c_low := by
      dsimp [c_low]; positivity
    calc (c_low / 18 : ℝ) * (B / Real.log (z : ℝ))
        = ((1 / 3 : ℝ) * (B / Real.log (z : ℝ)) * c_low) * (1 / 6) := by ring
      _ ≤ ((1 / 3 : ℝ) * (B / Real.log (z : ℝ)) * c_low) * (1 / (2 * s)) :=
          mul_le_mul_of_nonneg_left h_2s h_coeff_nn
      _ ≤ _ := h_sum_win.trans h_sub_sum
  have hc_low_pos : 0 < c_low := by dsimp [c_low]; positivity
  have h_B_crushes : 1070 * C₃ ≤ (c_low / 18 : ℝ) * B := by
    have h1 : 8000000 * C₃ ≤ B * c_low := (div_le_iff₀ hc_low_pos).mp hB_ge
    linarith only [h1, hC₃_ge1]
  have h_cancel : K * (1070 * (C₃ / Real.log (z : ℝ))) - K * ((c_low / 18 : ℝ) * (B / Real.log (z : ℝ))) ≤ 0 := by
    have h1 : 1070 * (C₃ / Real.log (z : ℝ)) ≤ (c_low / 18 : ℝ) * (B / Real.log (z : ℝ)) := by
      calc 1070 * (C₃ / Real.log (z : ℝ)) = (1070 * C₃) / Real.log (z : ℝ) := by ring
        _ ≤ ((c_low / 18 : ℝ) * B) / Real.log (z : ℝ) :=
            div_le_div_of_nonneg_right h_B_crushes hlogz_pos.le
        _ = (c_low / 18 : ℝ) * (B / Real.log (z : ℝ)) := by ring
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left h1 hK)
  have h_tail_w : (3 - s) / s + 40 * (C₃ / Real.log (z : ℝ)) ≤
      K * wDamp B z * ((3 - s) / s) + K * (40 * (C₃ / Real.log (z : ℝ))) := by
    have h_3s_nn : 0 ≤ (3 - s) / s := div_nonneg (by linarith only [hs3]) (by linarith only [hs1])
    have h1 : (3 - s) / s ≤ K * wDamp B z * ((3 - s) / s) := by
      calc (3 - s) / s = 1 * ((3 - s) / s) := (one_mul _).symm
        _ ≤ (K * wDamp B z) * ((3 - s) / s) := mul_le_mul_of_nonneg_right h_w_ge1 h_3s_nn
    have hc_nn : 0 ≤ 40 * (C₃ / Real.log (z : ℝ)) := by positivity
    have h2 : 40 * (C₃ / Real.log (z : ℝ)) ≤ K * (40 * (C₃ / Real.log (z : ℝ))) := by
      calc 40 * (C₃ / Real.log (z : ℝ)) = 1 * (40 * (C₃ / Real.log (z : ℝ))) := (one_mul _).symm
        _ ≤ K * (40 * (C₃ / Real.log (z : ℝ))) := mul_le_mul_of_nonneg_right (by linarith only [hK2]) hc_nn
    linarith only [h1, h2]
  have h_phi_eq : (riM - 3) / s + (3 - s) / s = riPhiUpper s - 1 := by
    have hs_le3 : s ≤ 3 := hs3.le
    unfold riPhiUpper
    simp only [hs_le3, ↓reduceIte]
    field_simp [show s ≠ 0 by linarith only [hs1]]; ring
  calc (mertensProd z₀ / mertensProd z) * deltaPlus D z₀ +
        ∑ p ∈ (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ (p : ℝ) ^ 3 < D),
          (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaMinus (D / (p : ℝ)) p +
        ∑ p ∈ (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ ¬ (p : ℝ) ^ 3 < D),
          mertensProd p / ((p : ℝ) * mertensProd z)
      ≤ (mertensProd z₀ / mertensProd z) * deltaPlus D z₀ +
          (K * wDamp B z * ∑ p ∈ z₂.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * g (Real.log D / Real.log (p : ℝ)) -
            K * ∑ p ∈ z₂.primesBelow \ z₀.primesBelow,
              (mertensProd p / ((p : ℝ) * mertensProd z)) *
                ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ)))) +
          K * (30 * (C₃ / Real.log (z : ℝ))) +
          ((3 - s) / s + 40 * (C₃ / Real.log (z : ℝ))) := by
        linarith only [h_split_p3, h_main_sum, h_tail_sum]
    _ ≤ (K * wDamp B z * ((riM - 3) / s) + K * (1000 * (C₃ / Real.log (z : ℝ)))) -
          K * ((c_low / 18 : ℝ) * (B / Real.log (z : ℝ))) +
          K * (30 * (C₃ / Real.log (z : ℝ))) +
          (K * wDamp B z * ((3 - s) / s) + K * (40 * (C₃ / Real.log (z : ℝ)))) := by
        have h1 : K * ((c_low / 18 : ℝ) * (B / Real.log (z : ℝ))) ≤
            K * ∑ p ∈ z₂.primesBelow \ z₀.primesBelow,
              (mertensProd p / ((p : ℝ) * mertensProd z)) *
                ((wDamp B z - wDamp B p) * g (Real.log D / Real.log (p : ℝ))) :=
          mul_le_mul_of_nonneg_left h_part2 hK
        linarith only [h_part1, h1, h_tail_w]
    _ = K * wDamp B z * ((riM - 3) / s + (3 - s) / s) +
          (K * (1070 * (C₃ / Real.log (z : ℝ))) - K * ((c_low / 18 : ℝ) * (B / Real.log (z : ℝ)))) := by
        ring
    _ ≤ K * wDamp B z * (riPhiUpper s - 1) := by
        rw [h_phi_eq]; linarith only [h_cancel]

private lemma lemma3_low_plus
    {C₃ B K : ℝ} (hC₃_ge1 : 1 ≤ C₃)
    (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hB_ge : 8000000 * C₃ / ((1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * 8)) ≤ B)
    (hK2 : 2 ≤ K)
    {z : ℕ} (hz_log17 : 17 * max (15 * B) (1000 * C₃) ≤ Real.log (z : ℝ))
    (ih : ∀ w : ℕ, 2 ≤ w → max (15 * B) (1000 * C₃) ≤ Real.log (w : ℝ) → w < z → ∀ D : ℝ,
      ((w : ℝ) ≤ D → deltaPlus D w ≤ K * wDamp B w * (riPhiUpper (Real.log D / Real.log (w : ℝ)) - 1)) ∧
      ((w : ℝ) ^ 2 ≤ D → deltaMinus D w ≤ K * wDamp B w * (1 - riPhiLower (Real.log D / Real.log (w : ℝ)))))
    {D : ℝ} (hzD : (z : ℝ) ≤ D) (hs3 : Real.log D / Real.log (z : ℝ) < 3) :
    deltaPlus D z ≤ K * wDamp B z * (riPhiUpper (Real.log D / Real.log (z : ℝ)) - 1) := by
  have hB : 0 ≤ B := by
    have h1 : (0 : ℝ) < (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * 8) := by positivity
    exact le_trans (div_nonneg (mul_nonneg (by norm_num) (by linarith only [hC₃_ge1])) h1.le) hB_ge
  have hL_nn : 0 ≤ max (15 * B) (1000 * C₃) := le_max_of_le_left (by linarith only [hB])
  have hz_log : max (15 * B) (1000 * C₃) ≤ Real.log (z : ℝ) := by linarith only [hz_log17, hL_nn]
  have hz_log1 : 1000 * C₃ ≤ Real.log (z : ℝ) := (le_max_right _ _).trans hz_log
  have hz_gt1 : 1 < z := by
    by_contra h
    have hz1 : z ≤ 1 := Nat.le_of_not_lt h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz1 with rfl | rfl
    · simp only [Nat.cast_zero, Real.log_zero] at hz_log1; linarith only [hz_log1, hC₃_ge1]
    · simp only [Nat.cast_one, Real.log_one] at hz_log1; linarith only [hz_log1, hC₃_ge1]
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith only [hz_log1, hC₃_ge1]
  have hD_pos : 0 < D := lt_of_lt_of_le hz_pos hzD
  have hD_gt1 : 1 < D := lt_of_lt_of_le (by exact_mod_cast hz_gt1) hzD
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  have hlogz_le_D : Real.log (z : ℝ) ≤ Real.log D := Real.log_le_log hz_pos hzD
  have hDa4 : D ^ (1 / 4 : ℝ) ≤ (z : ℝ) := by
    have hlog_lt : Real.log (D ^ (1 / 4 : ℝ)) ≤ Real.log (z : ℝ) := by
      rw [Real.log_rpow hD_pos]
      have h1 : Real.log D < 3 * Real.log (z : ℝ) := (div_lt_iff₀ hlogz_pos).mp hs3
      linarith only [h1, hlogz_pos]
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hD_pos _) hz_pos).mp hlog_lt
  obtain ⟨_, _, _, h_win_lb⟩ :=
    mertens_window_lower hC₃_ge1 hC₃ (by norm_num : (1 : ℝ) ≤ 4)
      (by norm_num : (4 : ℝ) + 1 ≤ 5) (by norm_num : (5 : ℝ) ≤ 12) hz_log1 hzD hDa4
  let z₀ : ℕ := ⌊D ^ (1 / 12 : ℝ)⌋₊
  let w₁ : ℕ := ⌊D ^ (1 / 5 : ℝ)⌋₊
  let w₂ : ℕ := ⌊D ^ (1 / 4 : ℝ)⌋₊
  let z₂ : ℕ := ⌊D ^ (1 / 3 : ℝ)⌋₊
  have hD_12_ge16 : 16 ≤ D ^ (1 / 12 : ℝ) := by
    have h1 : Real.log (16 : ℝ) ≤ Real.log (D ^ (1 / 12 : ℝ)) := by
      rw [Real.log_rpow hD_pos]
      have h16 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)
      linarith only [h16, hlogz_le_D, hz_log1, hC₃_ge1]
    exact (Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hD_pos _)).mp h1
  have hz₀_ge16 : 16 ≤ z₀ := Nat.le_floor hD_12_ge16
  have hD12_5 : D ^ (1 / 12 : ℝ) ≤ D ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hD_gt1.le (by norm_num)
  have hD5_4 : D ^ (1 / 5 : ℝ) ≤ D ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hD_gt1.le (by norm_num)
  have hD4_3 : D ^ (1 / 4 : ℝ) ≤ D ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hD_gt1.le (by norm_num)
  have hz₀_le_w₁ : z₀ ≤ w₁ := Nat.floor_mono hD12_5
  have hw₁_le_w₂ : w₁ ≤ w₂ := Nat.floor_mono hD5_4
  have hw₂_le_z₂ : w₂ ≤ z₂ := Nat.floor_mono hD4_3
  have hw₁_ge16 : 16 ≤ w₁ := hz₀_ge16.trans hz₀_le_w₁
  have hz₂_ge16 : 16 ≤ z₂ := hz₀_ge16.trans (hz₀_le_w₁.trans (hw₁_le_w₂.trans hw₂_le_z₂))
  have hz₂_lt_z : z₂ < z := by
    have h1 : D ^ (1 / 3 : ℝ) < (z : ℝ) := by
      have hlog : Real.log (D ^ (1 / 3 : ℝ)) < Real.log (z : ℝ) := by
        rw [Real.log_rpow hD_pos]
        have h1' : Real.log D < 3 * Real.log (z : ℝ) := (div_lt_iff₀ hlogz_pos).mp hs3
        linarith only [h1']
      exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos hD_pos _) hz_pos).mp hlog
    exact_mod_cast (Nat.floor_le (Real.rpow_nonneg hD_pos.le _)).trans_lt h1
  have hw₂_ub : (w₂ : ℝ) ≤ D ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hz₂_ub : (z₂ : ℝ) ≤ D ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hz₂_lb : D ^ (1 / 3 : ℝ) < (z₂ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlogz₀_bounds := log_floor_rpow_bounds hD_12_ge16
  have hlogw₁_bounds := log_floor_rpow_bounds (hD_12_ge16.trans hD12_5)
  have hlogz₂_bounds := log_floor_rpow_bounds (hD_12_ge16.trans (hD12_5.trans (hD5_4.trans hD4_3)))
  have hlogz₀_ge : (1 / 16 : ℝ) * Real.log D ≤ Real.log (z₀ : ℝ) := by
    have h1 : 1 / (z₀ : ℝ) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hz₀_ge16)
    have hlog12 : Real.log (D ^ (1 / 12 : ℝ)) = (1 / 12 : ℝ) * Real.log D := Real.log_rpow hD_pos _
    linarith only [hlogz₀_bounds.1, h1, hlog12, hlogz_le_D, hz_log1, hC₃_ge1]
  have hlogz₀_ge_z : (1 / 16 : ℝ) * Real.log (z : ℝ) ≤ Real.log (z₀ : ℝ) :=
    (mul_le_mul_of_nonneg_left hlogz_le_D (by norm_num)).trans hlogz₀_ge
  have hlogz₂_ge : (1 / 4 : ℝ) * Real.log D ≤ Real.log (z₂ : ℝ) := by
    have h1 : 1 / (z₂ : ℝ) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hz₂_ge16)
    have hlog3 : Real.log (D ^ (1 / 3 : ℝ)) = (1 / 3 : ℝ) * Real.log D := Real.log_rpow hD_pos _
    linarith only [hlogz₂_bounds.1, h1, hlog3, hlogz_le_D, hz_log1, hC₃_ge1]
  have hlogz₂_ge_z : (1 / 4 : ℝ) * Real.log (z : ℝ) ≤ Real.log (z₂ : ℝ) :=
    (mul_le_mul_of_nonneg_left hlogz_le_D (by norm_num)).trans hlogz₂_ge
  have hlogw₁_ge_D : (1 / 6 : ℝ) * Real.log D ≤ Real.log (w₁ : ℝ) := by
    have h1 : 1 / (w₁ : ℝ) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hw₁_ge16)
    have hlog5 : Real.log (D ^ (1 / 5 : ℝ)) = (1 / 5 : ℝ) * Real.log D := Real.log_rpow hD_pos _
    linarith only [hlogw₁_bounds.1, h1, hlog5, hlogz_le_D, hz_log1, hC₃_ge1]
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := by linarith only [hlogz₀_ge, hlogD_pos]
  have hlogz₂_pos : 0 < Real.log (z₂ : ℝ) := by linarith only [hlogz₂_ge, hlogD_pos]
  have hs₀_le13 : Real.log D / Real.log (z₀ : ℝ) ≤ 13 := by
    have h1 : 1 / (z₀ : ℝ) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hz₀_ge16)
    have hlog12 : Real.log (D ^ (1 / 12 : ℝ)) = (1 / 12 : ℝ) * Real.log D := Real.log_rpow hD_pos _
    have hge13 : (1 / 13 : ℝ) * Real.log D ≤ Real.log (z₀ : ℝ) := by
      linarith only [hlogz₀_bounds.1, h1, hlog12, hlogz_le_D, hz_log1, hC₃_ge1]
    rw [div_le_iff₀ hlogz₀_pos]; linarith only [hge13]
  have hs₂_ge3 : 3 ≤ Real.log D / Real.log (z₂ : ℝ) := by
    rw [le_div_iff₀ hlogz₂_pos]
    calc 3 * Real.log (z₂ : ℝ) ≤ 3 * Real.log (D ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogz₂_bounds.2 (by norm_num)
      _ = Real.log D := by rw [Real.log_rpow hD_pos]; ring
  have hs₂_le4 : Real.log D / Real.log (z₂ : ℝ) ≤ 4 := by
    rw [div_le_iff₀ hlogz₂_pos]; linarith only [hlogz₂_ge]
  have hlog_inv_z₂ : 1 / (z₂ : ℝ) ≤ 3 / Real.log (z : ℝ) := by
    have hz13_pos : (0 : ℝ) < (z : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have h_lt : (z : ℝ) ^ (1 / 3 : ℝ) - 1 < (z₂ : ℝ) := by
      have h1 : (z : ℝ) ^ (1 / 3 : ℝ) ≤ D ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow hz_pos.le hzD (by norm_num)
      linarith only [h1, hz₂_lb]
    have hlog_z13 : Real.log (z : ℝ) ≤ 3 * ((z : ℝ) ^ (1 / 3 : ℝ) - 1) := by
      have h1 : Real.log ((z : ℝ) ^ (1 / 3 : ℝ)) ≤ (z : ℝ) ^ (1 / 3 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hz13_pos
      rw [Real.log_rpow hz_pos] at h1; linarith only [h1]
    have hz₂_pos : (0 : ℝ) < (z₂ : ℝ) := by exact_mod_cast (by omega : 0 < z₂)
    rw [div_le_div_iff₀ hz₂_pos hlogz_pos]; linarith only [h_lt, hlog_z13]
  have hlogz₂_lb : (1 / 3 : ℝ) * Real.log D - 1 / (z₂ : ℝ) ≤ Real.log (z₂ : ℝ) := by
    have h1 := hlogz₂_bounds.1
    rw [Real.log_rpow hD_pos] at h1; exact h1
  have hVz₂_ub : mertensProd z₂ / mertensProd z ≤
      3 / (Real.log D / Real.log (z : ℝ)) + 40 * (C₃ / Real.log (z : ℝ)) :=
    lemma3_low_plus_Vz2_ub hC₃_ge1 (fun w z hw hwz ↦ (hC₃ w z hw hwz).2) hz_log1 hz₂_ge16 hz₂_lt_z
      hlogz₂_ge_z hD_gt1 hzD hlogz₂_lb
  exact lemma3_low_plus_core hC₃_ge1 hC₃ hB_ge hK2 hz_log17 ih hzD hs3 hz₀_ge16 hw₁_ge16
    hz₀_le_w₁ hw₁_le_w₂ hw₂_le_z₂ hz₂_lt_z hw₂_ub hz₂_ub hz₂_lb h_win_lb hlogz₀_ge_z hlogz₂_ge_z
    hlogw₁_ge_D hs₀_le13 hs₂_ge3 hs₂_le4 hlog_inv_z₂ hVz₂_ub

private lemma universal_fundamental_lemma :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ z : ℕ, 2 ≤ z → ∀ D : ℝ,
      ((z : ℝ) ≤ D → deltaPlus D z ≤ K * (riPhiUpper (Real.log D / Real.log (z : ℝ)) - 1)) ∧
      ((z : ℝ) ^ 2 ≤ D → deltaMinus D z ≤ K * (1 - riPhiLower (Real.log D / Real.log (z : ℝ)))) := by
  obtain ⟨C₃, hC₃_ge1, hC₃⟩ := exists_mertensRatio_const
  let c_low : ℝ := (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * 8)
  have hc_low_pos : 0 < c_low := by positivity
  let B : ℝ := 8000000 * C₃ / c_low
  have hB : 0 ≤ B := div_nonneg (by linarith) hc_low_pos.le
  have hB_ge : 8000000 * C₃ / c_low ≤ B := le_rfl
  let L : ℝ := max (15 * B) (1000 * C₃)
  have hL_pos : 0 < L := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let Z_star : ℕ := Nat.ceil (Real.exp (17 * L)) + 2
  have hZ_ge2 : 2 ≤ Z_star := by omega
  obtain ⟨K₀, hK₀_ge1, h_fin⟩ := lemma3_finite_base Z_star hZ_ge2
  let K : ℝ := 2 * K₀
  have hK2 : 2 ≤ K := by linarith
  have hK : 0 ≤ K := by linarith
  have h_ind : ∀ z : ℕ, 2 ≤ z → L ≤ Real.log (z : ℝ) → ∀ D : ℝ,
      ((z : ℝ) ≤ D → deltaPlus D z ≤ K * wDamp B z * (riPhiUpper (Real.log D / Real.log (z : ℝ)) - 1)) ∧
      ((z : ℝ) ^ 2 ≤ D → deltaMinus D z ≤ K * wDamp B z * (1 - riPhiLower (Real.log D / Real.log (z : ℝ)))) := by
    intro z
    induction z using Nat.strong_induction_on with
    | ind z ih =>
      intro hz2 hlogz_L D
      have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
      have hlogz_pos : 0 < Real.log (z : ℝ) := lt_of_lt_of_le hL_pos hlogz_L
      have hw_14_15 : (14 / 15 : ℝ) ≤ wDamp B z := by
        have h15 : 15 * B ≤ Real.log (z : ℝ) := (le_max_left _ _).trans hlogz_L
        have h1 : B / Real.log (z : ℝ) ≤ 1 / 15 := by
          rw [div_le_div_iff₀ hlogz_pos (by norm_num)]; linarith
        dsimp [wDamp]; linarith
      by_cases hz_lt : z < Z_star
      · have hfin := h_fin z hz2 hz_lt D
        have hK₀_le : K₀ ≤ K * wDamp B z := by dsimp [K]; nlinarith
        constructor
        · intro hzD
          have hs1 : 1 ≤ Real.log D / Real.log (z : ℝ) := by
            rw [le_div_iff₀ hlogz_pos, one_mul]; exact Real.log_le_log hz_pos hzD
          have hU_nn := (riPhiUpper_sub_one_pos hs1).le
          exact (hfin.1 hzD).trans (mul_le_mul_of_nonneg_right hK₀_le hU_nn)
        · intro hz2D
          have hs2 : 2 ≤ Real.log D / Real.log (z : ℝ) := by
            rw [le_div_iff₀ hlogz_pos]
            calc 2 * Real.log (z : ℝ) = Real.log ((z : ℝ) ^ 2) := by rw [Real.log_pow]; ring
              _ ≤ Real.log D := Real.log_le_log (by positivity) hz2D
          have hL_nn := (one_sub_riPhiLower_pos hs2).le
          exact (hfin.2 hz2D).trans (mul_le_mul_of_nonneg_right hK₀_le hL_nn)
      · have hz_ge_Z : Z_star ≤ z := Nat.le_of_not_lt hz_lt
        have hlogz_17L : 17 * L ≤ Real.log (z : ℝ) := by
          have h1 : Real.exp (17 * L) ≤ (Z_star : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp (17 * L)) ≤ Z_star))
          have h2 : Real.exp (17 * L) ≤ (z : ℝ) := h1.trans (by exact_mod_cast hz_ge_Z)
          have h3 : 17 * L ≤ Real.log (Real.exp (17 * L)) := by rw [Real.log_exp]
          exact h3.trans (Real.log_le_log (Real.exp_pos _) h2)
        constructor
        · intro hzD
          let ih' := fun w hw2 hlog hwz ↦ ih w hwz hw2 hlog
          by_cases hs10 : 10 ≤ Real.log D / Real.log (z : ℝ)
          · exact (lemma3_tail_s_ge10 hC₃_ge1 hC₃ hB hK hlogz_17L ih' hzD hs10).1
          · have hs_lt10 : Real.log D / Real.log (z : ℝ) < 10 := lt_of_not_ge hs10
            by_cases hs3 : 3 ≤ Real.log D / Real.log (z : ℝ)
            · exact lemma3_mid_plus hC₃_ge1 hC₃ hB_ge hK hlogz_17L ih' hzD hs3 hs_lt10
            · exact lemma3_low_plus hC₃_ge1 hC₃ hB_ge hK2 hlogz_17L ih' hzD (lt_of_not_ge hs3)
        · intro hz2D
          let ih' := fun w hw2 hlog hwz ↦ ih w hwz hw2 hlog
          have hz_ge1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
          have hzD : (z : ℝ) ≤ D := (le_self_pow₀ hz_ge1 (by norm_num)).trans hz2D
          by_cases hs10 : 10 ≤ Real.log D / Real.log (z : ℝ)
          · exact (lemma3_tail_s_ge10 hC₃_ge1 hC₃ hB hK hlogz_17L ih' hzD hs10).2
          · exact lemma3_mid_minus hC₃_ge1 hC₃ hB_ge hK hlogz_17L ih' hz2D (lt_of_not_ge hs10)
  refine ⟨K, hK2, fun z hz2 D ↦ ?_⟩
  by_cases hlog : L ≤ Real.log (z : ℝ)
  · have hw_le1 : wDamp B z ≤ 1 := wDamp_le_one hB hz2
    have hind := h_ind z hz2 hlog D
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    constructor
    · intro hzD
      have hs1 : 1 ≤ Real.log D / Real.log (z : ℝ) := by
        rw [le_div_iff₀ hlogz_pos, one_mul]; exact Real.log_le_log hz_pos hzD
      have hU_nn := (riPhiUpper_sub_one_pos hs1).le
      exact (hind.1 hzD).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK hw_le1) hU_nn)
    · intro hz2D
      have hs2 : 2 ≤ Real.log D / Real.log (z : ℝ) := by
        rw [le_div_iff₀ hlogz_pos]
        calc 2 * Real.log (z : ℝ) = Real.log ((z : ℝ) ^ 2) := by rw [Real.log_pow]; ring
          _ ≤ Real.log D := Real.log_le_log (by positivity) hz2D
      have hL_nn := (one_sub_riPhiLower_pos hs2).le
      exact (hind.2 hz2D).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK hw_le1) hL_nn)
  · have hz_lt : z < Z_star := by
      by_contra hge
      have h1 : Real.exp (17 * L) ≤ (z : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp (17 * L)) ≤ z))
      have h2 : 17 * L ≤ Real.log (z : ℝ) :=
        (by rw [Real.log_exp] : 17 * L ≤ Real.log (Real.exp (17 * L))).trans
          (Real.log_le_log (Real.exp_pos _) h1)
      exact hlog (by linarith)
    have hfin := h_fin z hz2 hz_lt D
    have hK₀_le : K₀ ≤ K := by dsimp [K]; linarith
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    constructor
    · intro hzD
      have hs1 : 1 ≤ Real.log D / Real.log (z : ℝ) := by
        rw [le_div_iff₀ hlogz_pos, one_mul]; exact Real.log_le_log hz_pos hzD
      exact (hfin.1 hzD).trans (mul_le_mul_of_nonneg_right hK₀_le (riPhiUpper_sub_one_pos hs1).le)
    · intro hz2D
      have hs2 : 2 ≤ Real.log D / Real.log (z : ℝ) := by
        rw [le_div_iff₀ hlogz_pos]
        calc 2 * Real.log (z : ℝ) = Real.log ((z : ℝ) ^ 2) := by rw [Real.log_pow]; ring
          _ ≤ Real.log D := Real.log_le_log (by positivity) hz2D
      exact (hfin.2 hz2D).trans (mul_le_mul_of_nonneg_right hK₀_le (one_sub_riPhiLower_pos hs2).le)

/-! ### Section 5: Finite Induction to Arbitrary Precision (`A2_01e2.2`) -/

private noncomputable def excessPlus (D : ℝ) (z : ℕ) : ℝ :=
  deltaPlus D z - (riPhiUpper (Real.log D / Real.log (z : ℝ)) - 1)

private noncomputable def excessMinus (D : ℝ) (z : ℕ) : ℝ :=
  deltaMinus D z - (1 - riPhiLower (Real.log D / Real.log (z : ℝ)))

private lemma excess_universal_bound :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ z : ℕ, 2 ≤ z → ∀ D : ℝ,
      ((z : ℝ) ≤ D → excessPlus D z ≤ K * (riPhiUpper (Real.log D / Real.log (z : ℝ)) - 1)) ∧
      ((z : ℝ) ^ 2 ≤ D → excessMinus D z ≤ K * (1 - riPhiLower (Real.log D / Real.log (z : ℝ)))) := by
  obtain ⟨K, hK2, hU⟩ := universal_fundamental_lemma
  refine ⟨K, hK2, fun z hz2 D ↦ ?_⟩
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  constructor
  · intro hzD
    have hs1 : 1 ≤ Real.log D / Real.log (z : ℝ) := by
      rw [le_div_iff₀ hlogz_pos, one_mul]; exact Real.log_le_log hz_pos hzD
    have hpos := (riPhiUpper_sub_one_pos hs1).le
    unfold excessPlus
    linarith only [(hU z hz2 D).1 hzD, hpos]
  · intro hz2D
    have hs2 : 2 ≤ Real.log D / Real.log (z : ℝ) := by
      rw [le_div_iff₀ hlogz_pos]
      calc 2 * Real.log (z : ℝ) = Real.log ((z : ℝ) ^ 2) := by rw [Real.log_pow]; ring
        _ ≤ Real.log D := Real.log_le_log (by positivity) hz2D
    have hpos := (one_sub_riPhiLower_pos hs2).le
    unfold excessMinus
    linarith only [(hU z hz2 D).2 hz2D, hpos]

private lemma riPhiUpper_sub_one_le_exp4_uPlus {s : ℝ} (hs : 1 ≤ s) :
    riPhiUpper s - 1 ≤ 3 * Real.exp 4 * uPlus s := by
  by_cases hs4 : s ≤ 4
  · have hu : Real.exp (-4) ≤ uPlus s := by
      unfold uPlus
      split_ifs with hs3
      · have h3s : 1 ≤ 3 / s := (one_le_div (by linarith)).mpr hs3.le
        calc Real.exp (-4) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by norm_num)
          _ = 1 * Real.exp (-3) := (one_mul _).symm
          _ ≤ (3 / s) * Real.exp (-3) := mul_le_mul_of_nonneg_right h3s (Real.exp_pos _).le
      · exact Real.exp_le_exp.mpr (by linarith only [hs4])
    have hle3 := riPhiUpper_sub_one_le_three hs
    have hexp_eq : 3 * Real.exp 4 * Real.exp (-4) = 3 := by
      rw [mul_assoc, ← Real.exp_add]; norm_num
    calc riPhiUpper s - 1 ≤ 3 := hle3
      _ = 3 * Real.exp 4 * Real.exp (-4) := hexp_eq.symm
      _ ≤ 3 * Real.exp 4 * uPlus s := mul_le_mul_of_nonneg_left hu (by positivity)
  · have hs_gt4 : 4 < s := lt_of_not_ge hs4
    rw [riPhiUpper_sub_one_eq_of_four_le hs_gt4.le]
    have hu : uPlus s = Real.exp (-s) := by
      unfold uPlus; simp only [show ¬(s < 3) by linarith only [hs_gt4], ↓reduceIte]
    rw [hu]
    have hexp1 : Real.exp (-(23 / 10 : ℝ) * (s - 4)) ≤ Real.exp (-(s - 4)) :=
      Real.exp_le_exp.mpr (by linarith only [hs_gt4])
    have hexp2 : Real.exp (-(s - 4)) = Real.exp 4 * Real.exp (-s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos _
    nlinarith only [hexp1, hexp2, hexp_pos, Real.exp_pos (4 : ℝ)]

private lemma one_sub_riPhiLower_le_exp4_uMinus {s : ℝ} (hs : 2 ≤ s) :
    1 - riPhiLower s ≤ 3 * Real.exp 4 * uMinus s := by
  by_cases hs4 : s ≤ 4
  · have hu : Real.exp (-4) ≤ uMinus s := by
      unfold uMinus; exact Real.exp_le_exp.mpr (by linarith only [hs4])
    have hle2 := one_sub_riPhiLower_le_two hs
    have hexp_eq : 3 * Real.exp 4 * Real.exp (-4) = 3 := by
      rw [mul_assoc, ← Real.exp_add]; norm_num
    calc 1 - riPhiLower s ≤ 2 := hle2
      _ ≤ 3 := by norm_num
      _ = 3 * Real.exp 4 * Real.exp (-4) := hexp_eq.symm
      _ ≤ 3 * Real.exp 4 * uMinus s := mul_le_mul_of_nonneg_left hu (by positivity)
  · have hs_gt4 : 4 < s := lt_of_not_ge hs4
    rw [one_sub_riPhiLower_eq_of_four_le hs_gt4.le]
    have hu : uMinus s = Real.exp (-s) := rfl
    rw [hu]
    have hexp1 : Real.exp (-(23 / 10 : ℝ) * (s - 4)) ≤ Real.exp (-(s - 4)) :=
      Real.exp_le_exp.mpr (by linarith only [hs_gt4])
    have hexp2 : Real.exp (-(s - 4)) = Real.exp 4 * Real.exp (-s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos _
    nlinarith only [hexp1, hexp2, hexp_pos, Real.exp_pos (4 : ℝ)]

private lemma lemma5_tail_bound {K Sstar η : ℝ} (hK : 0 ≤ K) (hS : 10 ≤ Sstar)
    (h_tail : (K / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (Sstar - 4)) ≤ η)
    (h_univ : ∀ z : ℕ, 2 ≤ z → ∀ D : ℝ,
      ((z : ℝ) ≤ D → excessPlus D z ≤ K * (riPhiUpper (Real.log D / Real.log (z : ℝ)) - 1)) ∧
      ((z : ℝ) ^ 2 ≤ D → excessMinus D z ≤ K * (1 - riPhiLower (Real.log D / Real.log (z : ℝ)))))
    {z : ℕ} (hz2 : 2 ≤ z) {D : ℝ} (hsS : Sstar ≤ Real.log D / Real.log (z : ℝ)) :
    ((z : ℝ) ≤ D → excessPlus D z ≤ η) ∧ ((z : ℝ) ^ 2 ≤ D → excessMinus D z ≤ η) := by
  have hs4 : 4 ≤ Real.log D / Real.log (z : ℝ) := by linarith only [hS, hsS]
  have hexp_le : Real.exp (-(23 / 10 : ℝ) * (Real.log D / Real.log (z : ℝ) - 4)) ≤
      Real.exp (-(23 / 10 : ℝ) * (Sstar - 4)) :=
    Real.exp_le_exp.mpr (by linarith only [hsS])
  constructor
  · intro hzD
    have h1 := (h_univ z hz2 D).1 hzD
    rw [riPhiUpper_sub_one_eq_of_four_le hs4] at h1
    nlinarith only [h1, h_tail, hexp_le, hK]
  · intro hz2D
    have h1 := (h_univ z hz2 D).2 hz2D
    rw [one_sub_riPhiLower_eq_of_four_le hs4] at h1
    nlinarith only [h1, h_tail, hexp_le, hK]

private lemma lemma5_choose_Sstar {K δ : ℝ} (hK : 2 ≤ K) (hδ : 0 < δ) :
    ∃ Sstar : ℝ, 10 ≤ Sstar ∧
      (K / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (Sstar - 4)) ≤ δ / (16 * (Sstar + 2)) := by
  let Sstar : ℝ := max 10 (4 + Real.log (64 * K / δ))
  have hS10 : 10 ≤ Sstar := le_max_left _ _
  have hS_log : 4 + Real.log (64 * K / δ) ≤ Sstar := le_max_right _ _
  let x : ℝ := Sstar - 4
  have hx6 : 6 ≤ x := by linarith only [hS10]
  have hS_eq : Sstar + 2 = x + 6 := by ring
  have hx_exp : x + 6 ≤ 2 * Real.exp x := by
    have h1 : x + 1 ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]
    have h2 : (5 : ℝ) ≤ Real.exp 6 := by
      have h3 : (7 : ℝ) ≤ Real.exp 6 := by linarith only [Real.add_one_le_exp (6 : ℝ)]
      linarith only [h3]
    have h4 : Real.exp 6 ≤ Real.exp x := Real.exp_le_exp.mpr hx6
    linarith only [h1, h2, h4]
  have hexp_split : Real.exp (-(23 / 10 : ℝ) * x) ≤ Real.exp (-2 * x) :=
    Real.exp_le_exp.mpr (by linarith only [hx6])
  have hexp_neg : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_cancel : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  have h_prod : (Sstar + 2) * Real.exp (-(23 / 10 : ℝ) * x) ≤ 2 * Real.exp (-x) := by
    calc (Sstar + 2) * Real.exp (-(23 / 10 : ℝ) * x)
        ≤ (x + 6) * Real.exp (-2 * x) :=
          mul_le_mul (by linarith only [hS_eq]) hexp_split (Real.exp_pos _).le (by linarith only [hx6])
      _ = ((x + 6) * Real.exp (-x)) * Real.exp (-x) := by rw [hexp_neg]; ring
      _ ≤ (2 * Real.exp x * Real.exp (-x)) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hx_exp (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = 2 * (Real.exp x * Real.exp (-x)) * Real.exp (-x) := by ring
      _ = 2 * Real.exp (-x) := by rw [hexp_cancel, mul_one]
  have h_expx_le : Real.exp (-x) ≤ δ / (64 * K) := by
    have h_arg_pos : 0 < 64 * K / δ := by positivity
    have h_le : Real.log (64 * K / δ) ≤ x := by linarith only [hS_log]
    calc Real.exp (-x) ≤ Real.exp (-Real.log (64 * K / δ)) := Real.exp_le_exp.mpr (by linarith only [h_le])
      _ = (64 * K / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log h_arg_pos]
      _ = δ / (64 * K) := by field_simp
  have hK_pos : 0 < K := by linarith only [hK]
  have hS2_pos : 0 < Sstar + 2 := by linarith only [hS10]
  refine ⟨Sstar, hS10, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  calc (K / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (Sstar - 4)) * (16 * (Sstar + 2))
      = (2 / 5 : ℝ) * K * ((Sstar + 2) * Real.exp (-(23 / 10 : ℝ) * x)) := by dsimp [x]; ring
    _ ≤ (2 / 5 : ℝ) * K * (2 * Real.exp (-x)) :=
        mul_le_mul_of_nonneg_left h_prod (by positivity)
    _ ≤ (2 / 5 : ℝ) * K * (2 * (δ / (64 * K))) := by gcongr
    _ = δ / 80 := by field_simp [hK_pos.ne']; ring
    _ ≤ δ := by linarith only [hδ]

private lemma lemma5_step_mid_plus_core
    {C₃ : ℝ} (hC₃_ge1 : 1 ≤ C₃)
    (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    {A₁ ρ δ δ' Sstar : ℝ} (hA₁ : 0 ≤ A₁) (hρ : 0 ≤ ρ) (hδ : 0 < δ)
    (hδ' : δ' ≤ δ / (16 * (Sstar + 2))) (hS10 : 10 ≤ Sstar)
    {z z₀ : ℕ} (hz₀_ge2 : 2 ≤ z₀) (hz₀_lt_z : z₀ < z)
    {D : ℝ} (hzD : (z : ℝ) ≤ D)
    (hs3 : 3 ≤ Real.log D / Real.log (z : ℝ))
    (_hs_le : Real.log D / Real.log (z : ℝ) ≤ Sstar)
    (hs₀_le : Real.log D / Real.log (z₀ : ℝ) ≤ Sstar + 2)
    (hlogz₀_C₃ : 16 * C₃ ≤ Real.log (z₀ : ℝ))
    (hlogz₀_ge : (1 / (Sstar + 2)) * Real.log (z : ℝ) ≤ Real.log (z₀ : ℝ))
    (hex_z₀ : excessPlus D z₀ ≤ δ / (16 * (Sstar + 2)))
    (h_ih : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
      excessMinus (D / (p : ℝ)) p ≤ A₁ * ρ * uMinus (Real.log (D / (p : ℝ)) / Real.log (p : ℝ)) + δ')
    (h_err : (3 * (Sstar + 2) ^ 2 + 25 + A₁ * ρ * (1 + (Sstar + 2) ^ 2)) * (C₃ / Real.log (z : ℝ)) ≤ δ / 8) :
    excessPlus D z ≤ A₁ * ((91 / 100 : ℝ) * ρ) * uPlus (Real.log D / Real.log (z : ℝ)) + δ / 2 := by
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hD_gt1 : 1 < D := lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < z)) hzD
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  have hD_ge1 : 1 ≤ D := hD_gt1.le
  have hz₀D : (z₀ : ℝ) ≤ D := (by exact_mod_cast hz₀_lt_z.le : (z₀ : ℝ) ≤ (z : ℝ)).trans hzD
  have hlogz_le_D : Real.log (z : ℝ) ≤ Real.log D := Real.log_le_log hz_pos hzD
  set s : ℝ := Real.log D / Real.log (z : ℝ)
  set s₀ : ℝ := Real.log D / Real.log (z₀ : ℝ)
  have hs_le_s₀ : s ≤ s₀ :=
    div_le_div_of_nonneg_left hlogD_pos.le hlogz₀_pos (Real.log_le_log hz₀_pos (by exact_mod_cast hz₀_lt_z.le))
  have hs_pos : 0 < s := by linarith only [hs3]
  have hS2_pos : 0 < Sstar + 2 := by linarith only [hS10]
  have h_all_p3 : ∀ p ∈ z.primesBelow \ z₀.primesBelow, (p : ℝ) ^ 3 < D := by
    intro p hp
    have hp_lt_z : (p : ℝ) < (z : ℝ) := by
      exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).1
    have hp_nn : 0 ≤ (p : ℝ) := by positivity
    have hz3_le_D : (z : ℝ) ^ 3 ≤ D := by
      have h1 : Real.log ((z : ℝ) ^ 3) ≤ Real.log D := by
        rw [Real.log_pow]; norm_num; exact (le_div_iff₀ hlogz_pos).mp hs3
      exact (Real.log_le_log_iff (by positivity) (by linarith only [hD_gt1])).mp h1
    exact (pow_lt_pow_left₀ hp_lt_z hp_nn (by norm_num)).trans_le hz3_le_D
  have h_filt_all : (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ (p : ℝ) ^ 3 < D) =
      z.primesBelow \ z₀.primesBelow := Finset.filter_true_of_mem h_all_p3
  have h_filt_empty : (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ ¬ (p : ℝ) ^ 3 < D) = ∅ :=
    Finset.filter_false_of_mem fun p hp h ↦ h (h_all_p3 p hp)
  have h_buch := deltaPlus_buchstab hD_ge1 hz₀_ge2 hz₀_lt_z.le hzD
  rw [h_filt_all, h_filt_empty, Finset.sum_empty, add_zero] at h_buch
  have hVz_pos := mertensProd_pos z
  have hV₀z_nn : 0 ≤ mertensProd z₀ / mertensProd z :=
    div_nonneg (mertensProd_pos z₀).le hVz_pos.le
  have hV₀z_ub : mertensProd z₀ / mertensProd z ≤ 2 * (Sstar + 2) := by
    have hr := hC₃ z₀ z hz₀_ge2 hz₀_lt_z.le
    have h_s0s_eq : Real.log (z : ℝ) / Real.log (z₀ : ℝ) = s₀ / s := by
      dsimp [s, s₀]; field_simp [hlogz_pos.ne', hlogz₀_pos.ne', hlogD_pos.ne']
    have hs0s_ub : s₀ / s ≤ Sstar + 2 := by
      rw [div_le_iff₀ hs_pos]
      have h1 : s₀ ≤ (Sstar + 2) * 1 := by linarith only [hs₀_le]
      have h2 : (Sstar + 2) * 1 ≤ (Sstar + 2) * s :=
        mul_le_mul_of_nonneg_left (by linarith only [hs3]) hS2_pos.le
      linarith only [h1, h2]
    have hC3_1 : C₃ / Real.log (z₀ : ℝ) ≤ 1 := by
      rw [div_le_one hlogz₀_pos]; linarith only [hC₃_ge1, hlogz₀_C₃]
    rw [h_s0s_eq] at hr
    have h1_le2 : 1 + C₃ / Real.log (z₀ : ℝ) ≤ 2 := by linarith only [hC3_1]
    have h_mul := mul_le_mul hs0s_ub h1_le2 (by positivity) hS2_pos.le
    linarith only [hr, h_mul]
  -- Decompose deltaPlus D z₀ and deltaMinus (D/p) p into Φ-part + excess-part
  have h_dp_eq : deltaPlus D z₀ = (riPhiUpper s₀ - 1) + excessPlus D z₀ := by
    unfold excessPlus; dsimp [s₀]; ring
  have h_dm_eq : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
      deltaMinus (D / (p : ℝ)) p =
        (1 - riPhiLower (Real.log D / Real.log (p : ℝ) - 1)) + excessMinus (D / (p : ℝ)) p := by
    intro p hp
    have hp_mem := Finset.mem_sdiff.mp hp
    have hp_prime := (Nat.mem_primesBelow.mp hp_mem.1).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have h_sp_sub : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = Real.log D / Real.log (p : ℝ) - 1 := by
      rw [Real.log_div (by linarith only [hD_gt1]) hp_pos.ne', sub_div,
        div_self (Real.log_pos (by exact_mod_cast hp_prime.one_lt)).ne']
    unfold excessMinus
    rw [h_sp_sub]; ring
  have h_sum_split :
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaMinus (D / (p : ℝ)) p =
        (∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) *
            (1 - riPhiLower (Real.log D / Real.log (p : ℝ) - 1))) +
        (∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * excessMinus (D / (p : ℝ)) p) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [h_dm_eq p hp, mul_add]
  -- Part 1: Φ-terms via Abel + riPhi_tail_int_le
  let g₁ : ℝ → ℝ := fun t ↦ 1 - riPhiLower (t - 1)
  obtain ⟨_, hU_anti, _, hL_cont, hL_mono, _⟩ := riPhi_continuous_mono_and_range
  have hg₁_cont : ContinuousOn g₁ (Set.Icc s s₀) :=
    continuousOn_const.sub (hL_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ show (2 : ℝ) ≤ t - 1 by linarith only [ht.1, hs3])
  have hg₁_anti : AntitoneOn g₁ (Set.Icc s s₀) := by
    intro a ha b hb hab
    dsimp [g₁]
    linarith only [hL_mono (by linarith only [ha.1, hs3] : (2 : ℝ) ≤ a - 1)
      (by linarith only [hb.1, hs3] : (2 : ℝ) ≤ b - 1) (by linarith only [hab])]
  have hg₁_nn : ∀ t ∈ Set.Icc s s₀, 0 ≤ g₁ t := fun t ht ↦
    (one_sub_riPhiLower_pos (by linarith only [ht.1, hs3])).le
  have h_ab₁ := abel_sdiff_antitone_upper hC₃ (by linarith only [hC₃_ge1])
    hz₀_ge2 hz₀_lt_z.le hD_gt1 hg₁_cont hg₁_anti hg₁_nn
  have h_tail₁ := riPhi_tail_int_le hs3 hs_le_s₀
  have h_V_diff₁ : (mertensProd z₀ / mertensProd z) * (riPhiUpper s₀ - 1) -
      (s₀ / s) * (riPhiUpper s₀ - 1) ≤ 3 * (Sstar + 2) ^ 2 * (C₃ / Real.log (z : ℝ)) := by
    have hr := hC₃ z₀ z hz₀_ge2 hz₀_lt_z.le
    have h_s0s_eq : Real.log (z : ℝ) / Real.log (z₀ : ℝ) = s₀ / s := by
      dsimp [s, s₀]; field_simp [hlogz_pos.ne', hlogz₀_pos.ne', hlogD_pos.ne']
    have hs0s_ub : s₀ / s ≤ Sstar + 2 := by
      rw [div_le_iff₀ hs_pos]
      have h1 : s₀ ≤ (Sstar + 2) * 1 := by linarith only [hs₀_le]
      have h2 : (Sstar + 2) * 1 ≤ (Sstar + 2) * s :=
        mul_le_mul_of_nonneg_left (by linarith only [hs3]) hS2_pos.le
      linarith only [h1, h2]
    have hinv_log : C₃ / Real.log (z₀ : ℝ) ≤ (Sstar + 2) * (C₃ / Real.log (z : ℝ)) := by
      have h1 : 1 / Real.log (z₀ : ℝ) ≤ (Sstar + 2) / Real.log (z : ℝ) := by
        rw [div_le_div_iff₀ hlogz₀_pos hlogz_pos]
        have h2 := mul_le_mul_of_nonneg_left hlogz₀_ge hS2_pos.le
        have h3 : (Sstar + 2) * ((1 / (Sstar + 2)) * Real.log (z : ℝ)) = Real.log (z : ℝ) := by
          field_simp [hS2_pos.ne']
        linarith only [h2, h3]
      calc C₃ / Real.log (z₀ : ℝ) = C₃ * (1 / Real.log (z₀ : ℝ)) := by ring
        _ ≤ C₃ * ((Sstar + 2) / Real.log (z : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by linarith only [hC₃_ge1])
        _ = (Sstar + 2) * (C₃ / Real.log (z : ℝ)) := by ring
    have hU₀_le : riPhiUpper s₀ - 1 ≤ 3 := riPhiUpper_sub_one_le_three (by linarith only [hs3, hs_le_s₀])
    have hU₀_nn : 0 ≤ riPhiUpper s₀ - 1 := (riPhiUpper_sub_one_pos (by linarith only [hs3, hs_le_s₀])).le
    rw [h_s0s_eq] at hr
    have hV_diff : mertensProd z₀ / mertensProd z - s₀ / s ≤
        (s₀ / s) * (C₃ / Real.log (z₀ : ℝ)) := by linarith only [hr]
    calc (mertensProd z₀ / mertensProd z) * (riPhiUpper s₀ - 1) - (s₀ / s) * (riPhiUpper s₀ - 1)
        = (mertensProd z₀ / mertensProd z - s₀ / s) * (riPhiUpper s₀ - 1) := by ring
      _ ≤ ((s₀ / s) * (C₃ / Real.log (z₀ : ℝ))) * (riPhiUpper s₀ - 1) :=
          mul_le_mul_of_nonneg_right hV_diff hU₀_nn
      _ ≤ ((Sstar + 2) * ((Sstar + 2) * (C₃ / Real.log (z : ℝ)))) * 3 := by
          have hC_nn : 0 ≤ C₃ / Real.log (z₀ : ℝ) := div_nonneg (by linarith only [hC₃_ge1]) hlogz₀_pos.le
          have hs0s_nn : 0 ≤ s₀ / s := div_nonneg (by linarith only [hs3, hs_le_s₀]) hs_pos.le
          exact mul_le_mul (mul_le_mul hs0s_ub hinv_log hC_nn hS2_pos.le) hU₀_le hU₀_nn (by positivity)
      _ = 3 * (Sstar + 2) ^ 2 * (C₃ / Real.log (z : ℝ)) := by ring
  have h_gs_err : (C₃ / Real.log (z : ℝ)) * g₁ s ≤ 2 * (C₃ / Real.log (z : ℝ)) := by
    have hg₁_le2 : g₁ s ≤ 2 := one_sub_riPhiLower_le_two (by linarith only [hs3])
    calc (C₃ / Real.log (z : ℝ)) * g₁ s ≤ (C₃ / Real.log (z : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left hg₁_le2 (div_nonneg (by linarith only [hC₃_ge1]) hlogz_pos.le)
      _ = 2 * (C₃ / Real.log (z : ℝ)) := by ring
  have h_mom_err : (2 * C₃ / (s * Real.log D)) * ∫ t in s..s₀, t * g₁ t ≤
      20 * (C₃ / Real.log (z : ℝ)) := by
    have h_mom := full_moment_lower_le hs3 hs_le_s₀
    have h_int_nn : 0 ≤ ∫ t in s..s₀, t * g₁ t := by
      refine intervalIntegral.integral_nonneg hs_le_s₀ fun t ht ↦ ?_
      exact mul_nonneg (by linarith only [ht.1, hs3]) (hg₁_nn t ht)
    have h_coef : 2 * C₃ / (s * Real.log D) ≤ (2 / 3 : ℝ) * (C₃ / Real.log (z : ℝ)) := by
      have h1 : 3 * Real.log (z : ℝ) ≤ s * Real.log D := by
        nlinarith only [hs3, hlogz_le_D, hlogz_pos]
      rw [show (2 / 3 : ℝ) * (C₃ / Real.log (z : ℝ)) = 2 * C₃ / (3 * Real.log (z : ℝ)) by ring]
      exact div_le_div_of_nonneg_left (by linarith only [hC₃_ge1]) (by positivity) h1
    calc (2 * C₃ / (s * Real.log D)) * ∫ t in s..s₀, t * g₁ t
        ≤ ((2 / 3 : ℝ) * (C₃ / Real.log (z : ℝ))) * 25 :=
          mul_le_mul h_coef h_mom h_int_nn (by positivity)
      _ ≤ 20 * (C₃ / Real.log (z : ℝ)) := by
          have hC_nn : 0 ≤ C₃ / Real.log (z : ℝ) := div_nonneg (by linarith only [hC₃_ge1]) hlogz_pos.le
          linarith only [hC_nn]
  have h_phi_part :
      (mertensProd z₀ / mertensProd z) * (riPhiUpper s₀ - 1) +
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) *
            (1 - riPhiLower (Real.log D / Real.log (p : ℝ) - 1)) ≤
        (riPhiUpper s - 1) + (3 * (Sstar + 2) ^ 2 + 22) * (C₃ / Real.log (z : ℝ)) := by
    dsimp only [g₁] at h_ab₁ h_gs_err h_mom_err
    have h_ab₁' :
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              (1 - riPhiLower (Real.log D / Real.log (p : ℝ) - 1)) ≤
          (1 / s) * (∫ t in s..s₀, 1 - riPhiLower (t - 1)) +
            (C₃ / Real.log (z : ℝ)) * (1 - riPhiLower (s - 1)) +
            (2 * C₃ / (s * Real.log D)) * (∫ t in s..s₀, t * (1 - riPhiLower (t - 1))) := h_ab₁
    linarith only [h_V_diff₁, h_ab₁', h_tail₁, h_gs_err, h_mom_err]
  -- Part 2: (V(z₀)/V(z)) * excessPlus D z₀
  have h_ex_z₀_part : (mertensProd z₀ / mertensProd z) * excessPlus D z₀ ≤ δ / 8 := by
    calc (mertensProd z₀ / mertensProd z) * excessPlus D z₀
        ≤ (mertensProd z₀ / mertensProd z) * (δ / (16 * (Sstar + 2))) :=
          mul_le_mul_of_nonneg_left hex_z₀ hV₀z_nn
      _ ≤ (2 * (Sstar + 2)) * (δ / (16 * (Sstar + 2))) :=
          mul_le_mul_of_nonneg_right hV₀z_ub (by positivity)
      _ = δ / 8 := by field_simp [hS2_pos.ne']; ring
  -- Part 3: ∑_{p ∈ z \ z₀} (V(p)/(p V(z))) * excessMinus (D/p) p
  have h_wt_nn : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
      0 ≤ mertensProd p / ((p : ℝ) * mertensProd z) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2.pos
    exact div_nonneg (mertensProd_pos p).le (mul_nonneg hp_pos.le hVz_pos.le)
  have h_wt_sum : ∑ p ∈ z.primesBelow \ z₀.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z) ≤
      2 * (Sstar + 2) := by
    have h_tel := mertensProd_telescoping hz₀_lt_z.le
    have h_eq : ∑ p ∈ z.primesBelow \ z₀.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z) =
        mertensProd z₀ / mertensProd z - 1 := by
      have h_sub : ∑ p ∈ z.primesBelow \ z₀.primesBelow, (1 / (p : ℝ)) * mertensProd p =
          mertensProd z₀ - mertensProd z := by linarith only [h_tel]
      calc ∑ p ∈ z.primesBelow \ z₀.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z)
          = (∑ p ∈ z.primesBelow \ z₀.primesBelow, (1 / (p : ℝ)) * mertensProd p) / mertensProd z := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
        _ = (mertensProd z₀ - mertensProd z) / mertensProd z := by rw [h_sub]
        _ = mertensProd z₀ / mertensProd z - 1 := by field_simp [hVz_pos.ne']
    linarith only [h_eq, hV₀z_ub]
  have h_ih_sum :
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * excessMinus (D / (p : ℝ)) p ≤
        (A₁ * ρ) * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) *
            uMinus (Real.log D / Real.log (p : ℝ) - 1) + δ / 8 := by
    have h_step1 :
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * excessMinus (D / (p : ℝ)) p ≤
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              (A₁ * ρ * uMinus (Real.log D / Real.log (p : ℝ) - 1) + δ') := by
      refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left ?_ (h_wt_nn p hp)
      have hp_mem := Finset.mem_sdiff.mp hp
      have hp_prime := (Nat.mem_primesBelow.mp hp_mem.1).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have h_sp_sub : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = Real.log D / Real.log (p : ℝ) - 1 := by
        rw [Real.log_div (by linarith only [hD_gt1]) hp_pos.ne', sub_div,
          div_self (Real.log_pos (by exact_mod_cast hp_prime.one_lt)).ne']
      simpa only [h_sp_sub] using h_ih p hp
    have h_split2 :
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              (A₁ * ρ * uMinus (Real.log D / Real.log (p : ℝ) - 1) + δ') =
          (A₁ * ρ) * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              uMinus (Real.log D / Real.log (p : ℝ) - 1) +
            δ' * ∑ p ∈ z.primesBelow \ z₀.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ by ring
    have h_wt_nn_sum : 0 ≤ ∑ p ∈ z.primesBelow \ z₀.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z) :=
      Finset.sum_nonneg h_wt_nn
    have h_delta_term : δ' * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
        mertensProd p / ((p : ℝ) * mertensProd z) ≤ δ / 8 := by
      calc δ' * ∑ p ∈ z.primesBelow \ z₀.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z)
          ≤ (δ / (16 * (Sstar + 2))) * (2 * (Sstar + 2)) :=
            mul_le_mul hδ' h_wt_sum h_wt_nn_sum (by positivity)
        _ = δ / 8 := by field_simp [hS2_pos.ne']; ring
    linarith only [h_step1, h_split2, h_delta_term]
  -- Apply abel_sdiff_antitone_upper to g₂(t) = uMinus(t - 1)
  let g₂ : ℝ → ℝ := fun t ↦ uMinus (t - 1)
  have hg₂_cont : ContinuousOn g₂ (Set.Icc s s₀) :=
    (uMinus_cont.comp (continuous_id.sub continuous_const)).continuousOn
  have hg₂_anti : AntitoneOn g₂ (Set.Icc s s₀) := fun a _ b _ hab ↦
    uMinus_anti (by linarith only [hab])
  have hg₂_nn : ∀ t ∈ Set.Icc s s₀, 0 ≤ g₂ t := fun t _ ↦ (Real.exp_pos _).le
  have h_ab₂ := abel_sdiff_antitone_upper hC₃ (by linarith only [hC₃_ge1])
    hz₀_ge2 hz₀_lt_z.le hD_gt1 hg₂_cont hg₂_anti hg₂_nn
  have h_con := uMinus_contract hs3 hs_le_s₀
  have h_g₂_le1 : g₂ s ≤ 1 := by
    dsimp [g₂, uMinus]; exact Real.exp_le_one_iff.mpr (by linarith only [hs3])
  have h_mom₂ : ∫ t in s..s₀, t * g₂ t ≤ (Sstar + 2) ^ 2 := by
    have h_cont_m : ContinuousOn (fun t : ℝ ↦ t * g₂ t) (Set.Icc s s₀) :=
      continuousOn_id.mul hg₂_cont
    have h_int_m := h_cont_m.intervalIntegrable_of_Icc (μ := volume) hs_le_s₀
    have h_mono := intervalIntegral.integral_mono_on hs_le_s₀ h_int_m
      (_root_.intervalIntegrable_const (c := Sstar + 2) (μ := volume)) fun t ht ↦ ?_
    · rw [intervalIntegral.integral_const, smul_eq_mul] at h_mono
      have h_len : s₀ - s ≤ Sstar + 2 := by linarith only [hs₀_le, hs3]
      calc ∫ t in s..s₀, t * g₂ t ≤ (s₀ - s) * (Sstar + 2) := h_mono
        _ ≤ (Sstar + 2) * (Sstar + 2) := mul_le_mul_of_nonneg_right h_len hS2_pos.le
        _ = (Sstar + 2) ^ 2 := by ring
    · have ht_le : t ≤ Sstar + 2 := ht.2.trans hs₀_le
      have ht_nn : 0 ≤ t := by linarith only [ht.1, hs3]
      have hg_le1 : g₂ t ≤ 1 := by
        dsimp [g₂, uMinus]; exact Real.exp_le_one_iff.mpr (by linarith only [ht.1, hs3])
      nlinarith only [ht_le, ht_nn, hg_le1]
  have h_mom₂_err : (2 * C₃ / (s * Real.log D)) * ∫ t in s..s₀, t * g₂ t ≤
      (Sstar + 2) ^ 2 * (C₃ / Real.log (z : ℝ)) := by
    have h_int_nn : 0 ≤ ∫ t in s..s₀, t * g₂ t := by
      refine intervalIntegral.integral_nonneg hs_le_s₀ fun t ht ↦ ?_
      exact mul_nonneg (by linarith only [ht.1, hs3]) (hg₂_nn t ht)
    have h_coef : 2 * C₃ / (s * Real.log D) ≤ C₃ / Real.log (z : ℝ) := by
      have h1 : 2 * Real.log (z : ℝ) ≤ s * Real.log D := by
        nlinarith only [hs3, hlogz_le_D, hlogz_pos]
      rw [show C₃ / Real.log (z : ℝ) = 2 * C₃ / (2 * Real.log (z : ℝ)) by ring]
      exact div_le_div_of_nonneg_left (by linarith only [hC₃_ge1]) (by positivity) h1
    exact (mul_le_mul h_coef h_mom₂ h_int_nn (by positivity)).trans_eq (mul_comm _ _)
  have h_u_sum :
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * uMinus (Real.log D / Real.log (p : ℝ) - 1) ≤
        (91 / 100 : ℝ) * uPlus s + (1 + (Sstar + 2) ^ 2) * (C₃ / Real.log (z : ℝ)) := by
    have hC_nn : 0 ≤ C₃ / Real.log (z : ℝ) := div_nonneg (by linarith only [hC₃_ge1]) hlogz_pos.le
    have h1 : (C₃ / Real.log (z : ℝ)) * g₂ s ≤ C₃ / Real.log (z : ℝ) := by nlinarith only [hC_nn, h_g₂_le1]
    dsimp only [g₂] at h_ab₂ h1 h_mom₂_err
    have h_ab₂' :
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              uMinus (Real.log D / Real.log (p : ℝ) - 1) ≤
          (1 / s) * (∫ t in s..s₀, uMinus (t - 1)) +
            (C₃ / Real.log (z : ℝ)) * uMinus (s - 1) +
            (2 * C₃ / (s * Real.log D)) * (∫ t in s..s₀, t * uMinus (t - 1)) := h_ab₂
    linarith only [h_ab₂', h_con, h1, h_mom₂_err]
  have hAρ_nn : 0 ≤ A₁ * ρ := mul_nonneg hA₁ hρ
  have h_u_scaled := mul_le_mul_of_nonneg_left h_u_sum hAρ_nn
  have h_total :
      deltaPlus D z ≤ (riPhiUpper s - 1) + A₁ * ((91 / 100 : ℝ) * ρ) * uPlus s + δ / 4 +
        (3 * (Sstar + 2) ^ 2 + 25 + A₁ * ρ * (1 + (Sstar + 2) ^ 2)) * (C₃ / Real.log (z : ℝ)) := by
    have h_u_add :
        (A₁ * ρ) * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              uMinus (Real.log D / Real.log (p : ℝ) - 1) + δ / 8 ≤
          (A₁ * ρ) * ((91 / 100 : ℝ) * uPlus s + (1 + (Sstar + 2) ^ 2) * (C₃ / Real.log (z : ℝ))) +
            δ / 8 := by
      linarith only [h_u_scaled]
    have h_ih_final := h_ih_sum.trans h_u_add
    have hC_nn : 0 ≤ C₃ / Real.log (z : ℝ) := div_nonneg (by linarith only [hC₃_ge1]) hlogz_pos.le
    rw [h_buch, h_dp_eq, h_sum_split]
    dsimp only [s] at h_phi_part h_ih_final ⊢
    linarith only [h_phi_part, h_ex_z₀_part, h_ih_final, hC_nn]
  unfold excessPlus
  dsimp only [s] at h_total ⊢
  linarith only [h_total, h_err, hδ]

private lemma lemma5_step_mid_minus_core
    {C₃ : ℝ} (hC₃_ge1 : 1 ≤ C₃)
    (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    {A₁ ρ δ δ' Sstar : ℝ} (hA₁ : 0 ≤ A₁) (hρ : 0 ≤ ρ) (hδ : 0 < δ)
    (hδ' : δ' ≤ δ / (16 * (Sstar + 2))) (hS10 : 10 ≤ Sstar)
    {z z₀ : ℕ} (hz₀_ge2 : 2 ≤ z₀) (hz₀_lt_z : z₀ < z)
    {D : ℝ} (hz2D : (z : ℝ) ^ 2 ≤ D)
    (hs2 : 2 ≤ Real.log D / Real.log (z : ℝ))
    (_hs_le : Real.log D / Real.log (z : ℝ) ≤ Sstar)
    (hs₀_le : Real.log D / Real.log (z₀ : ℝ) ≤ Sstar + 2)
    (hlogz₀_C₃ : 16 * C₃ ≤ Real.log (z₀ : ℝ))
    (hlogz₀_ge : (1 / (Sstar + 2)) * Real.log (z : ℝ) ≤ Real.log (z₀ : ℝ))
    (hex_z₀ : excessMinus D z₀ ≤ δ / (16 * (Sstar + 2)))
    (h_ih : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
      excessPlus (D / (p : ℝ)) p ≤ A₁ * ρ * uPlus (Real.log (D / (p : ℝ)) / Real.log (p : ℝ)) + δ')
    (h_err : (2 * (Sstar + 2) ^ 2 + 55 + A₁ * ρ * (3 + 3 * (Sstar + 2) ^ 2)) * (C₃ / Real.log (z : ℝ)) ≤ δ / 8) :
    excessMinus D z ≤ A₁ * ((91 / 100 : ℝ) * ρ) * uMinus (Real.log D / Real.log (z : ℝ)) + δ / 2 := by
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hz_ge1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hzD : (z : ℝ) ≤ D := (le_self_pow₀ hz_ge1 (by norm_num)).trans hz2D
  have hD_gt1 : 1 < D := lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < z)) hzD
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  have hD_ge1 : 1 ≤ D := hD_gt1.le
  have hlogz_le_D : Real.log (z : ℝ) ≤ Real.log D := Real.log_le_log hz_pos hzD
  set s : ℝ := Real.log D / Real.log (z : ℝ)
  set s₀ : ℝ := Real.log D / Real.log (z₀ : ℝ)
  have hs_le_s₀ : s ≤ s₀ :=
    div_le_div_of_nonneg_left hlogD_pos.le hlogz₀_pos (Real.log_le_log hz₀_pos (by exact_mod_cast hz₀_lt_z.le))
  have hs_pos : 0 < s := by linarith only [hs2]
  have hS2_pos : 0 < Sstar + 2 := by linarith only [hS10]
  have h_buch := deltaMinus_buchstab hD_ge1 hz₀_ge2 hz₀_lt_z.le hzD
  have hVz_pos := mertensProd_pos z
  have hV₀z_nn : 0 ≤ mertensProd z₀ / mertensProd z :=
    div_nonneg (mertensProd_pos z₀).le hVz_pos.le
  have hV₀z_ub : mertensProd z₀ / mertensProd z ≤ 2 * (Sstar + 2) := by
    have hr := hC₃ z₀ z hz₀_ge2 hz₀_lt_z.le
    have h_s0s_eq : Real.log (z : ℝ) / Real.log (z₀ : ℝ) = s₀ / s := by
      dsimp [s, s₀]; field_simp [hlogz_pos.ne', hlogz₀_pos.ne', hlogD_pos.ne']
    have hs0s_ub : s₀ / s ≤ Sstar + 2 := by
      rw [div_le_iff₀ hs_pos]
      have h1 : s₀ ≤ (Sstar + 2) * 1 := by linarith only [hs₀_le]
      have h2 : (Sstar + 2) * 1 ≤ (Sstar + 2) * s :=
        mul_le_mul_of_nonneg_left (by linarith only [hs2]) hS2_pos.le
      linarith only [h1, h2]
    have hC3_1 : C₃ / Real.log (z₀ : ℝ) ≤ 1 := by
      rw [div_le_one hlogz₀_pos]; linarith only [hC₃_ge1, hlogz₀_C₃]
    rw [h_s0s_eq] at hr
    have h1_le2 : 1 + C₃ / Real.log (z₀ : ℝ) ≤ 2 := by linarith only [hC3_1]
    have h_mul := mul_le_mul hs0s_ub h1_le2 (by positivity) hS2_pos.le
    linarith only [hr, h_mul]
  have h_dm_eq : deltaMinus D z₀ = (1 - riPhiLower s₀) + excessMinus D z₀ := by
    unfold excessMinus; dsimp [s₀]; ring
  have h_dp_eq : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
      deltaPlus (D / (p : ℝ)) p =
        (riPhiUpper (Real.log D / Real.log (p : ℝ) - 1) - 1) + excessPlus (D / (p : ℝ)) p := by
    intro p hp
    have hp_mem := Finset.mem_sdiff.mp hp
    have hp_prime := (Nat.mem_primesBelow.mp hp_mem.1).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have h_sp_sub : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = Real.log D / Real.log (p : ℝ) - 1 := by
      rw [Real.log_div (by linarith only [hD_gt1]) hp_pos.ne', sub_div,
        div_self (Real.log_pos (by exact_mod_cast hp_prime.one_lt)).ne']
    unfold excessPlus
    rw [h_sp_sub]; ring
  have h_sum_split :
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaPlus (D / (p : ℝ)) p =
        (∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) *
            (riPhiUpper (Real.log D / Real.log (p : ℝ) - 1) - 1)) +
        (∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * excessPlus (D / (p : ℝ)) p) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [h_dp_eq p hp, mul_add]
  -- Part 1: Φ-terms via Abel + riPhiUpper_tail_int_le
  let g₁ : ℝ → ℝ := fun t ↦ riPhiUpper (t - 1) - 1
  obtain ⟨hU_cont, hU_anti, _, _, _, _⟩ := riPhi_continuous_mono_and_range
  have hg₁_cont : ContinuousOn g₁ (Set.Icc s s₀) :=
    (hU_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ show (1 : ℝ) ≤ t - 1 by linarith only [ht.1, hs2]).sub continuousOn_const
  have hg₁_anti : AntitoneOn g₁ (Set.Icc s s₀) := by
    intro a ha b hb hab
    dsimp [g₁]
    linarith only [hU_anti (by linarith only [ha.1, hs2] : (1 : ℝ) ≤ a - 1)
      (by linarith only [hb.1, hs2] : (1 : ℝ) ≤ b - 1) (by linarith only [hab])]
  have hg₁_nn : ∀ t ∈ Set.Icc s s₀, 0 ≤ g₁ t := fun t ht ↦
    (riPhiUpper_sub_one_pos (by linarith only [ht.1, hs2])).le
  have h_ab₁ := abel_sdiff_antitone_upper hC₃ (by linarith only [hC₃_ge1])
    hz₀_ge2 hz₀_lt_z.le hD_gt1 hg₁_cont hg₁_anti hg₁_nn
  have h_tail₁ := riPhiUpper_tail_int_le hs2 hs_le_s₀
  have h_V_diff₁ : (mertensProd z₀ / mertensProd z) * (1 - riPhiLower s₀) -
      (s₀ / s) * (1 - riPhiLower s₀) ≤ 2 * (Sstar + 2) ^ 2 * (C₃ / Real.log (z : ℝ)) := by
    have hr := hC₃ z₀ z hz₀_ge2 hz₀_lt_z.le
    have h_s0s_eq : Real.log (z : ℝ) / Real.log (z₀ : ℝ) = s₀ / s := by
      dsimp [s, s₀]; field_simp [hlogz_pos.ne', hlogz₀_pos.ne', hlogD_pos.ne']
    have hs0s_ub : s₀ / s ≤ Sstar + 2 := by
      rw [div_le_iff₀ hs_pos]
      have h1 : s₀ ≤ (Sstar + 2) * 1 := by linarith only [hs₀_le]
      have h2 : (Sstar + 2) * 1 ≤ (Sstar + 2) * s :=
        mul_le_mul_of_nonneg_left (by linarith only [hs2]) hS2_pos.le
      linarith only [h1, h2]
    have hinv_log : C₃ / Real.log (z₀ : ℝ) ≤ (Sstar + 2) * (C₃ / Real.log (z : ℝ)) := by
      have h1 : 1 / Real.log (z₀ : ℝ) ≤ (Sstar + 2) / Real.log (z : ℝ) := by
        rw [div_le_div_iff₀ hlogz₀_pos hlogz_pos]
        have h2 := mul_le_mul_of_nonneg_left hlogz₀_ge hS2_pos.le
        have h3 : (Sstar + 2) * ((1 / (Sstar + 2)) * Real.log (z : ℝ)) = Real.log (z : ℝ) := by
          field_simp [hS2_pos.ne']
        linarith only [h2, h3]
      calc C₃ / Real.log (z₀ : ℝ) = C₃ * (1 / Real.log (z₀ : ℝ)) := by ring
        _ ≤ C₃ * ((Sstar + 2) / Real.log (z : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by linarith only [hC₃_ge1])
        _ = (Sstar + 2) * (C₃ / Real.log (z : ℝ)) := by ring
    have hL₀_le : 1 - riPhiLower s₀ ≤ 2 := one_sub_riPhiLower_le_two (by linarith only [hs2, hs_le_s₀])
    have hL₀_nn : 0 ≤ 1 - riPhiLower s₀ := (one_sub_riPhiLower_pos (by linarith only [hs2, hs_le_s₀])).le
    rw [h_s0s_eq] at hr
    have hV_diff : mertensProd z₀ / mertensProd z - s₀ / s ≤
        (s₀ / s) * (C₃ / Real.log (z₀ : ℝ)) := by linarith only [hr]
    calc (mertensProd z₀ / mertensProd z) * (1 - riPhiLower s₀) - (s₀ / s) * (1 - riPhiLower s₀)
        = (mertensProd z₀ / mertensProd z - s₀ / s) * (1 - riPhiLower s₀) := by ring
      _ ≤ ((s₀ / s) * (C₃ / Real.log (z₀ : ℝ))) * (1 - riPhiLower s₀) :=
          mul_le_mul_of_nonneg_right hV_diff hL₀_nn
      _ ≤ ((Sstar + 2) * ((Sstar + 2) * (C₃ / Real.log (z : ℝ)))) * 2 := by
          have hC_nn : 0 ≤ C₃ / Real.log (z₀ : ℝ) := div_nonneg (by linarith only [hC₃_ge1]) hlogz₀_pos.le
          exact mul_le_mul (mul_le_mul hs0s_ub hinv_log hC_nn hS2_pos.le) hL₀_le hL₀_nn (by positivity)
      _ = 2 * (Sstar + 2) ^ 2 * (C₃ / Real.log (z : ℝ)) := by ring
  have h_gs_err : (C₃ / Real.log (z : ℝ)) * g₁ s ≤ 3 * (C₃ / Real.log (z : ℝ)) := by
    have hg₁_le3 : g₁ s ≤ 3 := riPhiUpper_sub_one_le_three (by linarith only [hs2])
    calc (C₃ / Real.log (z : ℝ)) * g₁ s ≤ (C₃ / Real.log (z : ℝ)) * 3 :=
          mul_le_mul_of_nonneg_left hg₁_le3 (div_nonneg (by linarith only [hC₃_ge1]) hlogz_pos.le)
      _ = 3 * (C₃ / Real.log (z : ℝ)) := by ring
  have h_mom_err : (2 * C₃ / (s * Real.log D)) * ∫ t in s..s₀, t * g₁ t ≤
      50 * (C₃ / Real.log (z : ℝ)) := by
    have h_mom := full_moment_upper_le hs2 hs_le_s₀
    have h_int_nn : 0 ≤ ∫ t in s..s₀, t * g₁ t := by
      refine intervalIntegral.integral_nonneg hs_le_s₀ fun t ht ↦ ?_
      exact mul_nonneg (by linarith only [ht.1, hs2]) (hg₁_nn t ht)
    have h_coef : 2 * C₃ / (s * Real.log D) ≤ C₃ / Real.log (z : ℝ) := by
      have h1 : 2 * Real.log (z : ℝ) ≤ s * Real.log D := by
        nlinarith only [hs2, hlogz_le_D, hlogz_pos]
      rw [show C₃ / Real.log (z : ℝ) = 2 * C₃ / (2 * Real.log (z : ℝ)) by ring]
      exact div_le_div_of_nonneg_left (by linarith only [hC₃_ge1]) (by positivity) h1
    exact (mul_le_mul h_coef h_mom h_int_nn (by positivity)).trans_eq (mul_comm _ _)
  have h_phi_part :
      (mertensProd z₀ / mertensProd z) * (1 - riPhiLower s₀) +
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) *
            (riPhiUpper (Real.log D / Real.log (p : ℝ) - 1) - 1) ≤
        (1 - riPhiLower s) + (2 * (Sstar + 2) ^ 2 + 53) * (C₃ / Real.log (z : ℝ)) := by
    dsimp only [g₁] at h_ab₁ h_gs_err h_mom_err
    have h_ab₁' :
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              (riPhiUpper (Real.log D / Real.log (p : ℝ) - 1) - 1) ≤
          (1 / s) * (∫ t in s..s₀, riPhiUpper (t - 1) - 1) +
            (C₃ / Real.log (z : ℝ)) * (riPhiUpper (s - 1) - 1) +
            (2 * C₃ / (s * Real.log D)) * (∫ t in s..s₀, t * (riPhiUpper (t - 1) - 1)) := h_ab₁
    linarith only [h_V_diff₁, h_ab₁', h_tail₁, h_gs_err, h_mom_err]
  -- Part 2: (V(z₀)/V(z)) * excessMinus D z₀
  have h_ex_z₀_part : (mertensProd z₀ / mertensProd z) * excessMinus D z₀ ≤ δ / 8 := by
    calc (mertensProd z₀ / mertensProd z) * excessMinus D z₀
        ≤ (mertensProd z₀ / mertensProd z) * (δ / (16 * (Sstar + 2))) :=
          mul_le_mul_of_nonneg_left hex_z₀ hV₀z_nn
      _ ≤ (2 * (Sstar + 2)) * (δ / (16 * (Sstar + 2))) :=
          mul_le_mul_of_nonneg_right hV₀z_ub (by positivity)
      _ = δ / 8 := by field_simp [hS2_pos.ne']; ring
  -- Part 3: ∑_{p ∈ z \ z₀} (V(p)/(p V(z))) * excessPlus (D/p) p
  have h_wt_nn : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
      0 ≤ mertensProd p / ((p : ℝ) * mertensProd z) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2.pos
    exact div_nonneg (mertensProd_pos p).le (mul_nonneg hp_pos.le hVz_pos.le)
  have h_wt_sum : ∑ p ∈ z.primesBelow \ z₀.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z) ≤
      2 * (Sstar + 2) := by
    have h_tel := mertensProd_telescoping hz₀_lt_z.le
    have h_eq : ∑ p ∈ z.primesBelow \ z₀.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z) =
        mertensProd z₀ / mertensProd z - 1 := by
      have h_sub : ∑ p ∈ z.primesBelow \ z₀.primesBelow, (1 / (p : ℝ)) * mertensProd p =
          mertensProd z₀ - mertensProd z := by linarith only [h_tel]
      calc ∑ p ∈ z.primesBelow \ z₀.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z)
          = (∑ p ∈ z.primesBelow \ z₀.primesBelow, (1 / (p : ℝ)) * mertensProd p) / mertensProd z := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
        _ = (mertensProd z₀ - mertensProd z) / mertensProd z := by rw [h_sub]
        _ = mertensProd z₀ / mertensProd z - 1 := by field_simp [hVz_pos.ne']
    linarith only [h_eq, hV₀z_ub]
  have h_ih_sum :
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * excessPlus (D / (p : ℝ)) p ≤
        (A₁ * ρ) * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) *
            uPlus (Real.log D / Real.log (p : ℝ) - 1) + δ / 8 := by
    have h_step1 :
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * excessPlus (D / (p : ℝ)) p ≤
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              (A₁ * ρ * uPlus (Real.log D / Real.log (p : ℝ) - 1) + δ') := by
      refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left ?_ (h_wt_nn p hp)
      have hp_mem := Finset.mem_sdiff.mp hp
      have hp_prime := (Nat.mem_primesBelow.mp hp_mem.1).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have h_sp_sub : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = Real.log D / Real.log (p : ℝ) - 1 := by
        rw [Real.log_div (by linarith only [hD_gt1]) hp_pos.ne', sub_div,
          div_self (Real.log_pos (by exact_mod_cast hp_prime.one_lt)).ne']
      simpa only [h_sp_sub] using h_ih p hp
    have h_split2 :
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              (A₁ * ρ * uPlus (Real.log D / Real.log (p : ℝ) - 1) + δ') =
          (A₁ * ρ) * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              uPlus (Real.log D / Real.log (p : ℝ) - 1) +
            δ' * ∑ p ∈ z.primesBelow \ z₀.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ by ring
    have h_wt_nn_sum : 0 ≤ ∑ p ∈ z.primesBelow \ z₀.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z) :=
      Finset.sum_nonneg h_wt_nn
    have h_delta_term : δ' * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
        mertensProd p / ((p : ℝ) * mertensProd z) ≤ δ / 8 := by
      calc δ' * ∑ p ∈ z.primesBelow \ z₀.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z)
          ≤ (δ / (16 * (Sstar + 2))) * (2 * (Sstar + 2)) :=
            mul_le_mul hδ' h_wt_sum h_wt_nn_sum (by positivity)
        _ = δ / 8 := by field_simp [hS2_pos.ne']; ring
    linarith only [h_step1, h_split2, h_delta_term]
  -- Apply abel_sdiff_antitone_upper to g₂(t) = uPlus(t - 1)
  let g₂ : ℝ → ℝ := fun t ↦ uPlus (t - 1)
  have hg₂_cont : ContinuousOn g₂ (Set.Icc s s₀) :=
    uPlus_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ show (1 : ℝ) ≤ t - 1 by linarith only [ht.1, hs2]
  have hg₂_anti : AntitoneOn g₂ (Set.Icc s s₀) := by
    intro a ha b hb hab
    have ha2 : 2 ≤ a := by dsimp [s] at ha; linarith only [hs2, ha.1]
    have hb2 : 2 ≤ b := by dsimp [s] at hb; linarith only [hs2, hb.1]
    exact uPlus_anti (show (1 : ℝ) ≤ a - 1 by linarith only [ha2])
      (show (1 : ℝ) ≤ b - 1 by linarith only [hb2]) (by linarith only [hab])
  have hg₂_nn : ∀ t ∈ Set.Icc s s₀, 0 ≤ g₂ t := fun t ht ↦
    (uPlus_pos (by linarith only [ht.1, hs2])).le
  have h_ab₂ := abel_sdiff_antitone_upper hC₃ (by linarith only [hC₃_ge1])
    hz₀_ge2 hz₀_lt_z.le hD_gt1 hg₂_cont hg₂_anti hg₂_nn
  have h_con := uPlus_contract hs2 hs_le_s₀
  have h_u_le3 : ∀ {t : ℝ}, 1 ≤ t → uPlus t ≤ 3 := fun ht ↦ by
    have h1 := uPlus_le_three_exp_neg_three ht
    have h2 : Real.exp (-3 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith only [h1, h2]
  have h_g₂_le3 : g₂ s ≤ 3 := h_u_le3 (by linarith only [hs2])
  have h_mom₂ : ∫ t in s..s₀, t * g₂ t ≤ 3 * (Sstar + 2) ^ 2 := by
    have h_cont_m : ContinuousOn (fun t : ℝ ↦ t * g₂ t) (Set.Icc s s₀) :=
      continuousOn_id.mul hg₂_cont
    have h_int_m := h_cont_m.intervalIntegrable_of_Icc (μ := volume) hs_le_s₀
    have h_mono := intervalIntegral.integral_mono_on hs_le_s₀ h_int_m
      (_root_.intervalIntegrable_const (c := 3 * (Sstar + 2)) (μ := volume)) fun t ht ↦ ?_
    · rw [intervalIntegral.integral_const, smul_eq_mul] at h_mono
      have h_len : s₀ - s ≤ Sstar + 2 := by linarith only [hs₀_le, hs2]
      calc ∫ t in s..s₀, t * g₂ t ≤ (s₀ - s) * (3 * (Sstar + 2)) := h_mono
        _ ≤ (Sstar + 2) * (3 * (Sstar + 2)) := mul_le_mul_of_nonneg_right h_len (by positivity)
        _ = 3 * (Sstar + 2) ^ 2 := by ring
    · have ht_le : t ≤ Sstar + 2 := ht.2.trans hs₀_le
      have ht_nn : 0 ≤ t := by linarith only [ht.1, hs2]
      have hg_le3 : g₂ t ≤ 3 := h_u_le3 (by linarith only [ht.1, hs2])
      nlinarith only [ht_le, ht_nn, hg_le3]
  have h_mom₂_err : (2 * C₃ / (s * Real.log D)) * ∫ t in s..s₀, t * g₂ t ≤
      3 * (Sstar + 2) ^ 2 * (C₃ / Real.log (z : ℝ)) := by
    have h_int_nn : 0 ≤ ∫ t in s..s₀, t * g₂ t := by
      refine intervalIntegral.integral_nonneg hs_le_s₀ fun t ht ↦ ?_
      exact mul_nonneg (by linarith only [ht.1, hs2]) (hg₂_nn t ht)
    have h_coef : 2 * C₃ / (s * Real.log D) ≤ C₃ / Real.log (z : ℝ) := by
      have h1 : 2 * Real.log (z : ℝ) ≤ s * Real.log D := by
        nlinarith only [hs2, hlogz_le_D, hlogz_pos]
      rw [show C₃ / Real.log (z : ℝ) = 2 * C₃ / (2 * Real.log (z : ℝ)) by ring]
      exact div_le_div_of_nonneg_left (by linarith only [hC₃_ge1]) (by positivity) h1
    exact (mul_le_mul h_coef h_mom₂ h_int_nn (by positivity)).trans_eq (mul_comm _ _)
  have h_u_sum :
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * uPlus (Real.log D / Real.log (p : ℝ) - 1) ≤
        (91 / 100 : ℝ) * uMinus s + (3 + 3 * (Sstar + 2) ^ 2) * (C₃ / Real.log (z : ℝ)) := by
    have hC_nn : 0 ≤ C₃ / Real.log (z : ℝ) := div_nonneg (by linarith only [hC₃_ge1]) hlogz_pos.le
    have h1 : (C₃ / Real.log (z : ℝ)) * g₂ s ≤ 3 * (C₃ / Real.log (z : ℝ)) := by
      nlinarith only [hC_nn, h_g₂_le3]
    dsimp only [g₂] at h_ab₂ h1 h_mom₂_err
    have h_ab₂' :
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              uPlus (Real.log D / Real.log (p : ℝ) - 1) ≤
          (1 / s) * (∫ t in s..s₀, uPlus (t - 1)) +
            (C₃ / Real.log (z : ℝ)) * uPlus (s - 1) +
            (2 * C₃ / (s * Real.log D)) * (∫ t in s..s₀, t * uPlus (t - 1)) := h_ab₂
    linarith only [h_ab₂', h_con, h1, h_mom₂_err]
  have hAρ_nn : 0 ≤ A₁ * ρ := mul_nonneg hA₁ hρ
  have h_u_scaled := mul_le_mul_of_nonneg_left h_u_sum hAρ_nn
  have h_total :
      deltaMinus D z ≤ (1 - riPhiLower s) + A₁ * ((91 / 100 : ℝ) * ρ) * uMinus s + δ / 4 +
        (2 * (Sstar + 2) ^ 2 + 55 + A₁ * ρ * (3 + 3 * (Sstar + 2) ^ 2)) * (C₃ / Real.log (z : ℝ)) := by
    have h_u_add :
        (A₁ * ρ) * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              uPlus (Real.log D / Real.log (p : ℝ) - 1) + δ / 8 ≤
          (A₁ * ρ) * ((91 / 100 : ℝ) * uMinus s + (3 + 3 * (Sstar + 2) ^ 2) * (C₃ / Real.log (z : ℝ))) +
            δ / 8 := by
      linarith only [h_u_scaled]
    have h_ih_final := h_ih_sum.trans h_u_add
    have hC_nn : 0 ≤ C₃ / Real.log (z : ℝ) := div_nonneg (by linarith only [hC₃_ge1]) hlogz_pos.le
    rw [h_buch, h_dm_eq, h_sum_split]
    dsimp only [s] at h_phi_part h_ih_final ⊢
    linarith only [h_phi_part, h_ex_z₀_part, h_ih_final, hC_nn]
  unfold excessMinus
  dsimp only [s] at h_total ⊢
  linarith only [h_total, h_err, hδ]

private lemma lemma5_step_low_plus_core
    {C₃ K : ℝ} (hC₃_ge1 : 1 ≤ C₃) (hK2 : 2 ≤ K)
    (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (h_univ : ∀ z : ℕ, 2 ≤ z → ∀ D : ℝ,
      ((z : ℝ) ≤ D → deltaPlus D z ≤ K * (riPhiUpper (Real.log D / Real.log (z : ℝ)) - 1)) ∧
      ((z : ℝ) ^ 2 ≤ D → deltaMinus D z ≤ K * (1 - riPhiLower (Real.log D / Real.log (z : ℝ)))))
    {A₁ ρ' δ : ℝ} (hA₁ : 0 ≤ A₁) (hρ' : 0 ≤ ρ') (hδ : 0 < δ)
    {z z₂ : ℕ} (hz₂_ge2 : 2 ≤ z₂) (hz₂_lt_z : z₂ < z)
    {D : ℝ} (hzD : (z : ℝ) ≤ D)
    (hs3_lt : Real.log D / Real.log (z : ℝ) < 3)
    (hz₂_ub : (z₂ : ℝ) ≤ D ^ (1 / 3 : ℝ))
    (hz₂_lb : D ^ (1 / 3 : ℝ) < (z₂ : ℝ) + 1)
    (hlogz₂_C₃ : 16 * C₃ ≤ Real.log (z₂ : ℝ))
    (hlogz₂_lb : (1 / 3 : ℝ) * Real.log D - 1 / (z₂ : ℝ) ≤ Real.log (z₂ : ℝ))
    (hs₂_ge3 : 3 ≤ Real.log D / Real.log (z₂ : ℝ))
    (hs₂_le4 : Real.log D / Real.log (z₂ : ℝ) ≤ 4)
    (h_ex_z₂ : excessPlus D z₂ ≤ A₁ * ρ' * uPlus (Real.log D / Real.log (z₂ : ℝ)) + δ / 16)
    (h_err_log : (16 + 4 * A₁ * ρ') * (C₃ / Real.log (z₂ : ℝ)) ≤ δ / 4)
    (h_err_z₂ : (3 + 10 * K) * (1 / (z₂ : ℝ)) ≤ δ / 4) :
    excessPlus D z ≤ A₁ * ρ' * uPlus (Real.log D / Real.log (z : ℝ)) + δ := by
  have hz₂_pos : (0 : ℝ) < (z₂ : ℝ) := by exact_mod_cast (by omega : 0 < z₂)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz₂_pos : 0 < Real.log (z₂ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₂))
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hD_gt1 : 1 < D := lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < z)) hzD
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  have hD_ge1 : 1 ≤ D := hD_gt1.le
  set s : ℝ := Real.log D / Real.log (z : ℝ)
  set s₂ : ℝ := Real.log D / Real.log (z₂ : ℝ)
  have hs1 : 1 ≤ s := by
    rw [le_div_iff₀ hlogz_pos, one_mul]; exact Real.log_le_log hz_pos hzD
  have hs_pos : 0 < s := by linarith only [hs1]
  have hVz_pos := mertensProd_pos z
  have hVz₂_pos := mertensProd_pos z₂
  have hVz₂z_nn : 0 ≤ mertensProd z₂ / mertensProd z := div_nonneg hVz₂_pos.le hVz_pos.le
  have h_s2s_eq : Real.log (z : ℝ) / Real.log (z₂ : ℝ) = s₂ / s := by
    dsimp [s, s₂]; field_simp [hlogz_pos.ne', hlogz₂_pos.ne', hlogD_pos.ne']
  have hr := hC₃ z₂ z hz₂_ge2 hz₂_lt_z.le
  rw [h_s2s_eq] at hr
  have hC₃_le1 : C₃ / Real.log (z₂ : ℝ) ≤ 1 / 16 := by
    rw [div_le_iff₀ hlogz₂_pos]; linarith only [hlogz₂_C₃]
  have hs2s_le4 : s₂ / s ≤ 4 := by
    rw [div_le_iff₀ hs_pos]; linarith only [hs₂_le4, hs1]
  have hs2s_nn : 0 ≤ s₂ / s := div_nonneg (by linarith only [hs₂_ge3]) hs_pos.le
  have hVz₂z_ub : mertensProd z₂ / mertensProd z ≤ 5 := by
    have h1 : (s₂ / s) * (1 + C₃ / Real.log (z₂ : ℝ)) ≤ 4 * (1 + 1 / 16) := by
      have h_nn : 0 ≤ 1 + C₃ / Real.log (z₂ : ℝ) := by
        linarith only [div_nonneg (by linarith only [hC₃_ge1]) hlogz₂_pos.le]
      exact mul_le_mul hs2s_le4 (by linarith only [hC₃_le1]) h_nn (by norm_num)
    linarith only [hr, h1]
  have h_buch := deltaPlus_buchstab hD_ge1 hz₂_ge2 hz₂_lt_z.le hzD
  have h_tel := mertensProd_telescoping hz₂_lt_z.le
  have h_tail_sum :
      ∑ p ∈ (z.primesBelow \ z₂.primesBelow).filter (fun p : ℕ ↦ ¬ (p : ℝ) ^ 3 < D),
          mertensProd p / ((p : ℝ) * mertensProd z) ≤ mertensProd z₂ / mertensProd z - 1 := by
    have h_wt_nn : ∀ p ∈ z.primesBelow \ z₂.primesBelow,
        0 ≤ mertensProd p / ((p : ℝ) * mertensProd z) := by
      intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2.pos
      exact div_nonneg (mertensProd_pos p).le (mul_nonneg hp_pos.le hVz_pos.le)
    have h_sub_sum :
        ∑ p ∈ (z.primesBelow \ z₂.primesBelow).filter (fun p : ℕ ↦ ¬ (p : ℝ) ^ 3 < D),
            mertensProd p / ((p : ℝ) * mertensProd z) ≤
          ∑ p ∈ z.primesBelow \ z₂.primesBelow,
            mertensProd p / ((p : ℝ) * mertensProd z) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ ↦ h_wt_nn p hp
    have h_eq : ∑ p ∈ z.primesBelow \ z₂.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z) =
        mertensProd z₂ / mertensProd z - 1 := by
      have h_sub : ∑ p ∈ z.primesBelow \ z₂.primesBelow, (1 / (p : ℝ)) * mertensProd p =
          mertensProd z₂ - mertensProd z := by linarith only [h_tel]
      calc ∑ p ∈ z.primesBelow \ z₂.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z)
          = (∑ p ∈ z.primesBelow \ z₂.primesBelow, (1 / (p : ℝ)) * mertensProd p) / mertensProd z := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
        _ = (mertensProd z₂ - mertensProd z) / mertensProd z := by rw [h_sub]
        _ = mertensProd z₂ / mertensProd z - 1 := by field_simp [hVz_pos.ne']
    linarith only [h_sub_sum, h_eq]
  have h_filt_sub : (z.primesBelow \ z₂.primesBelow).filter (fun p : ℕ ↦ (p : ℝ) ^ 3 < D) ⊆ {z₂} := by
    intro p hp
    rw [Finset.mem_singleton]
    have hp_mem := Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1
    have hp_lt_D3 : (p : ℝ) ^ 3 < D := (Finset.mem_filter.mp hp).2
    have hp_prime := (Nat.mem_primesBelow.mp hp_mem.1).2
    have hp_ge : z₂ ≤ p := by
      by_contra hlt
      exact hp_mem.2 (Nat.mem_primesBelow.mpr ⟨lt_of_not_ge hlt, hp_prime⟩)
    by_contra hne
    have hp_gt : z₂ + 1 ≤ p := by omega
    have h1 : D ^ (1 / 3 : ℝ) < (p : ℝ) := hz₂_lb.trans_le (by exact_mod_cast hp_gt)
    have h2 : D < (p : ℝ) ^ 3 := by
      calc D = (D ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hD_gt1])]; norm_num
        _ < (p : ℝ) ^ 3 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
    linarith only [hp_lt_D3, h2]
  have h_p3_term :
      ∑ p ∈ (z.primesBelow \ z₂.primesBelow).filter (fun p : ℕ ↦ (p : ℝ) ^ 3 < D),
          (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaMinus (D / (p : ℝ)) p ≤
        10 * K * (1 / (z₂ : ℝ)) := by
    have h_nn : ∀ p ∈ ({z₂} : Finset ℕ),
        0 ≤ (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaMinus (D / (p : ℝ)) p := by
      intro p hp
      rw [Finset.mem_singleton] at hp; rw [hp]
      have hz2_cube : (z₂ : ℝ) ^ 3 ≤ D := by
        calc (z₂ : ℝ) ^ 3 ≤ (D ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := pow_le_pow_left₀ hz₂_pos.le hz₂_ub 3
          _ = D := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hD_gt1])]; norm_num
      have hz2_sq : (z₂ : ℝ) ^ 2 ≤ D / (z₂ : ℝ) := by
        rw [le_div_iff₀ hz₂_pos]; linarith only [hz2_cube]
      have hD_z2 : 1 ≤ D / (z₂ : ℝ) :=
        (by exact_mod_cast Nat.one_le_pow 2 z₂ (by omega) : (1 : ℝ) ≤ (z₂ : ℝ) ^ 2).trans hz2_sq
      exact mul_nonneg (div_nonneg hVz₂_pos.le (mul_nonneg hz₂_pos.le hVz_pos.le))
        (deltaMinus_nonneg hD_z2 (by
          have hz1 : (1 : ℝ) ≤ (z₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ z₂)
          exact (le_self_pow₀ hz1 (by norm_num)).trans hz2_sq))
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg h_filt_sub fun p hp _ ↦ h_nn p hp
    rw [Finset.sum_singleton] at h1
    have hz2_cube : (z₂ : ℝ) ^ 3 ≤ D := by
      calc (z₂ : ℝ) ^ 3 ≤ (D ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := pow_le_pow_left₀ hz₂_pos.le hz₂_ub 3
        _ = D := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hD_gt1])]; norm_num
    have hz2_sq : (z₂ : ℝ) ^ 2 ≤ D / (z₂ : ℝ) := by
      rw [le_div_iff₀ hz₂_pos]; linarith only [hz2_cube]
    have hdm_le : deltaMinus (D / (z₂ : ℝ)) z₂ ≤ 2 * K := by
      have h2 := (h_univ z₂ hz₂_ge2 (D / (z₂ : ℝ))).2 hz2_sq
      have hlog_z2_sq : 2 ≤ Real.log (D / (z₂ : ℝ)) / Real.log (z₂ : ℝ) := by
        rw [le_div_iff₀ hlogz₂_pos]
        calc 2 * Real.log (z₂ : ℝ) = Real.log ((z₂ : ℝ) ^ 2) := by rw [Real.log_pow]; ring
          _ ≤ Real.log (D / (z₂ : ℝ)) := Real.log_le_log (by positivity) hz2_sq
      have hL2 := one_sub_riPhiLower_le_two hlog_z2_sq
      have hK_nn : 0 ≤ K := by linarith only [hK2]
      calc deltaMinus (D / (z₂ : ℝ)) z₂
          ≤ K * (1 - riPhiLower (Real.log (D / (z₂ : ℝ)) / Real.log (z₂ : ℝ))) := h2
        _ ≤ K * 2 := mul_le_mul_of_nonneg_left hL2 hK_nn
        _ = 2 * K := by ring
    have hwt : mertensProd z₂ / ((z₂ : ℝ) * mertensProd z) ≤ 5 * (1 / (z₂ : ℝ)) := by
      rw [show mertensProd z₂ / ((z₂ : ℝ) * mertensProd z) =
          (mertensProd z₂ / mertensProd z) * (1 / (z₂ : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right hVz₂z_ub (by positivity)
    have hdm_nn : 0 ≤ deltaMinus (D / (z₂ : ℝ)) z₂ := by
      have hD_z2 : 1 ≤ D / (z₂ : ℝ) :=
        (by exact_mod_cast Nat.one_le_pow 2 z₂ (by omega) : (1 : ℝ) ≤ (z₂ : ℝ) ^ 2).trans hz2_sq
      have hz1 : (1 : ℝ) ≤ (z₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ z₂)
      exact deltaMinus_nonneg hD_z2 ((le_self_pow₀ hz1 (by norm_num)).trans hz2_sq)
    calc ∑ p ∈ (z.primesBelow \ z₂.primesBelow).filter (fun p : ℕ ↦ (p : ℝ) ^ 3 < D),
            (mertensProd p / ((p : ℝ) * mertensProd z)) * deltaMinus (D / (p : ℝ)) p
        ≤ (mertensProd z₂ / ((z₂ : ℝ) * mertensProd z)) * deltaMinus (D / (z₂ : ℝ)) z₂ := h1
      _ ≤ (5 * (1 / (z₂ : ℝ))) * (2 * K) := mul_le_mul hwt hdm_le hdm_nn (by positivity)
      _ = 10 * K * (1 / (z₂ : ℝ)) := by ring
  have h_dp_eq : deltaPlus D z₂ = (riPhiUpper s₂ - 1) + excessPlus D z₂ := by
    unfold excessPlus; dsimp [s₂]; ring
  have h_phi_part :
      (mertensProd z₂ / mertensProd z) * riPhiUpper s₂ - 1 ≤
        (riPhiUpper s - 1) + 16 * (C₃ / Real.log (z₂ : ℝ)) + 3 * (1 / (z₂ : ℝ)) := by
    have hU2_pos : 0 < riPhiUpper s₂ := by
      linarith only [riPhiUpper_sub_one_pos (by linarith only [hs₂_ge3] : 1 ≤ s₂)]
    have hU2_le4 : riPhiUpper s₂ ≤ 4 := by
      linarith only [riPhiUpper_sub_one_le_three (by linarith only [hs₂_ge3] : 1 ≤ s₂)]
    have h_step1 : (mertensProd z₂ / mertensProd z) * riPhiUpper s₂ ≤
        (s₂ / s) * riPhiUpper s₂ + 16 * (C₃ / Real.log (z₂ : ℝ)) := by
      have h_mul := mul_le_mul_of_nonneg_right hr hU2_pos.le
      have h_err1 : (s₂ / s) * (C₃ / Real.log (z₂ : ℝ)) * riPhiUpper s₂ ≤
          16 * (C₃ / Real.log (z₂ : ℝ)) := by
        have hC_nn : 0 ≤ C₃ / Real.log (z₂ : ℝ) := div_nonneg (by linarith only [hC₃_ge1]) hlogz₂_pos.le
        calc (s₂ / s) * (C₃ / Real.log (z₂ : ℝ)) * riPhiUpper s₂
            ≤ (4 * (C₃ / Real.log (z₂ : ℝ))) * 4 := by
              exact mul_le_mul (mul_le_mul_of_nonneg_right hs2s_le4 hC_nn) hU2_le4 hU2_pos.le (by positivity)
          _ = 16 * (C₃ / Real.log (z₂ : ℝ)) := by ring
      linarith only [h_mul, h_err1]
    have h_mul_ub : s₂ * (riPhiUpper s₂ - 1) ≤ riM - 3 := mul_riPhiUpper_sub_one_le hs₂_ge3
    have h_s2_phi : s₂ * riPhiUpper s₂ ≤ riM + (s₂ - 3) := by linarith only [h_mul_ub]
    have h_div_s : (s₂ / s) * riPhiUpper s₂ ≤ riM / s + (s₂ - 3) / s := by
      rw [div_mul_eq_mul_div, ← add_div]
      exact div_le_div_of_nonneg_right h_s2_phi hs_pos.le
    have h_phi_s : riPhiUpper s = riM / s := by
      unfold riPhiUpper; simp only [hs3_lt.le, ↓reduceIte]
    have h_s2_sub3_div : (s₂ - 3) / s ≤ s₂ - 3 :=
      div_le_self (by linarith only [hs₂_ge3]) hs1
    have h_s2_sub3_z2 : s₂ - 3 ≤ 3 * (1 / (z₂ : ℝ)) := by
      have hlog_ge1 : 1 ≤ Real.log (z₂ : ℝ) := by linarith only [hC₃_ge1, hlogz₂_C₃]
      have h_num : Real.log D - 3 * Real.log (z₂ : ℝ) ≤ 3 * (1 / (z₂ : ℝ)) := by
        linarith only [hlogz₂_lb]
      have h_num_nn : 0 ≤ Real.log D - 3 * Real.log (z₂ : ℝ) := by
        have h_le : 3 * Real.log (z₂ : ℝ) ≤ Real.log D := (le_div_iff₀ hlogz₂_pos).mp hs₂_ge3
        linarith only [h_le]
      have h_eq : s₂ - 3 = (Real.log D - 3 * Real.log (z₂ : ℝ)) / Real.log (z₂ : ℝ) := by
        dsimp [s₂]; field_simp [hlogz₂_pos.ne']
      rw [h_eq]
      exact (div_le_self h_num_nn hlog_ge1).trans h_num
    linarith only [h_step1, h_div_s, h_phi_s, h_s2_sub3_div, h_s2_sub3_z2]
  have h_ex_part :
      (mertensProd z₂ / mertensProd z) * excessPlus D z₂ ≤
        A₁ * ρ' * uPlus s + 4 * A₁ * ρ' * (C₃ / Real.log (z₂ : ℝ)) + 5 * (δ / 16) := by
    have h_u_pos : 0 < uPlus s₂ := uPlus_pos (by linarith only [hs₂_ge3])
    have h_rhs_nn : 0 ≤ A₁ * ρ' * uPlus s₂ + δ / 16 := by
      have := mul_nonneg (mul_nonneg hA₁ hρ') h_u_pos.le
      linarith only [this, hδ]
    have h1 := mul_le_mul_of_nonneg_left h_ex_z₂ hVz₂z_nn
    rw [mul_add] at h1
    have h2 : (mertensProd z₂ / mertensProd z) * (A₁ * ρ' * uPlus s₂) ≤
        A₁ * ρ' * uPlus s + 4 * A₁ * ρ' * (C₃ / Real.log (z₂ : ℝ)) := by
      have h_s2u : (s₂ / s) * uPlus s₂ ≤ uPlus s := by
        have hu_s : uPlus s = (3 / s) * Real.exp (-3) := by
          unfold uPlus; simp only [hs3_lt, ↓reduceIte]
        have hu_s₂ : uPlus s₂ = Real.exp (-s₂) := by
          unfold uPlus; simp only [show ¬(s₂ < 3) by linarith only [hs₂_ge3], ↓reduceIte]
        have h_exp_s2 : s₂ * Real.exp (-s₂) ≤ 3 * Real.exp (-3) := by
          have h_div3 : s₂ / 3 ≤ Real.exp (s₂ - 3) := by
            have h1' := Real.add_one_le_exp (s₂ - 3)
            linarith only [h1', hs₂_ge3]
          have h_e : Real.exp (s₂ - 3) = Real.exp (-3) / Real.exp (-s₂) := by
            rw [← Real.exp_sub]; congr 1; ring
          rw [h_e, div_le_div_iff₀ (by norm_num) (Real.exp_pos (-s₂))] at h_div3
          linarith only [h_div3]
        rw [hu_s, hu_s₂]
        calc (s₂ / s) * Real.exp (-s₂) = (s₂ * Real.exp (-s₂)) / s := by ring
          _ ≤ (3 * Real.exp (-3)) / s := div_le_div_of_nonneg_right h_exp_s2 hs_pos.le
          _ = (3 / s) * Real.exp (-3) := by ring
      have h_u_le1 : uPlus s₂ ≤ 1 := by
        have h_eq : uPlus s₂ = Real.exp (-s₂) := by
          unfold uPlus; simp only [show ¬(s₂ < 3) by linarith only [hs₂_ge3], ↓reduceIte]
        rw [h_eq]; exact Real.exp_le_one_iff.mpr (by linarith only [hs₂_ge3])
      have h_Aρ_nn : 0 ≤ A₁ * ρ' := mul_nonneg hA₁ hρ'
      have h_mul := mul_le_mul_of_nonneg_right hr (mul_nonneg h_Aρ_nn h_u_pos.le)
      have h_err2 : (s₂ / s) * (C₃ / Real.log (z₂ : ℝ)) * (A₁ * ρ' * uPlus s₂) ≤
          4 * A₁ * ρ' * (C₃ / Real.log (z₂ : ℝ)) := by
        have hC_nn : 0 ≤ C₃ / Real.log (z₂ : ℝ) := div_nonneg (by linarith only [hC₃_ge1]) hlogz₂_pos.le
        calc (s₂ / s) * (C₃ / Real.log (z₂ : ℝ)) * (A₁ * ρ' * uPlus s₂)
            ≤ (4 * (C₃ / Real.log (z₂ : ℝ))) * (A₁ * ρ' * 1) := by
              exact mul_le_mul (mul_le_mul_of_nonneg_right hs2s_le4 hC_nn)
                (mul_le_mul_of_nonneg_left h_u_le1 h_Aρ_nn)
                (mul_nonneg h_Aρ_nn h_u_pos.le) (by positivity)
          _ = 4 * A₁ * ρ' * (C₃ / Real.log (z₂ : ℝ)) := by ring
      calc (mertensProd z₂ / mertensProd z) * (A₁ * ρ' * uPlus s₂)
          ≤ ((s₂ / s) + (s₂ / s) * (C₃ / Real.log (z₂ : ℝ))) * (A₁ * ρ' * uPlus s₂) := by
              simpa only [mul_add, mul_one] using h_mul
        _ = A₁ * ρ' * ((s₂ / s) * uPlus s₂) + (s₂ / s) * (C₃ / Real.log (z₂ : ℝ)) * (A₁ * ρ' * uPlus s₂) := by ring
        _ ≤ A₁ * ρ' * uPlus s + 4 * A₁ * ρ' * (C₃ / Real.log (z₂ : ℝ)) :=
              add_le_add (mul_le_mul_of_nonneg_left h_s2u h_Aρ_nn) h_err2
    have h3 : (mertensProd z₂ / mertensProd z) * (δ / 16) ≤ 5 * (δ / 16) :=
      mul_le_mul_of_nonneg_right hVz₂z_ub (by positivity)
    linarith only [h1, h2, h3]
  have h_combined :
      deltaPlus D z ≤ (riPhiUpper s - 1) + A₁ * ρ' * uPlus s + 5 * (δ / 16) +
        (16 + 4 * A₁ * ρ') * (C₃ / Real.log (z₂ : ℝ)) + (3 + 10 * K) * (1 / (z₂ : ℝ)) := by
    have h_buch_le :
        deltaPlus D z ≤
          (mertensProd z₂ / mertensProd z) * deltaPlus D z₂ +
            (mertensProd z₂ / mertensProd z - 1) + 10 * K * (1 / (z₂ : ℝ)) := by
      linarith only [h_buch, h_p3_term, h_tail_sum]
    have h_rewrite :
        (mertensProd z₂ / mertensProd z) * deltaPlus D z₂ + (mertensProd z₂ / mertensProd z - 1) =
          ((mertensProd z₂ / mertensProd z) * riPhiUpper s₂ - 1) +
            (mertensProd z₂ / mertensProd z) * excessPlus D z₂ := by
      rw [h_dp_eq]; ring
    rw [h_rewrite] at h_buch_le
    linarith only [h_buch_le, h_phi_part, h_ex_part]
  unfold excessPlus
  dsimp only [s] at h_combined ⊢
  linarith only [h_combined, h_err_log, h_err_z₂, hδ]

private lemma lemma5_mid_prep
    {C₃ Sstar : ℝ} (hS10 : 10 ≤ Sstar) {Z_n z : ℕ} (hZn2 : 2 ≤ Z_n) (hz2 : 2 ≤ z)
    (hlog_Zn : (Sstar + 2) * (Real.log (Z_n : ℝ) + 4) ≤ Real.log (z : ℝ))
    (hlog_C₃ : (Sstar + 2) * (16 * C₃) ≤ Real.log (z : ℝ))
    (hlog_S2 : (Sstar + 2) * max 16 (Sstar + 2) ≤ Real.log (z : ℝ))
    {D : ℝ} (hzD : (z : ℝ) ≤ D) (hs_le : Real.log D / Real.log (z : ℝ) ≤ Sstar) :
    let z₀ := ⌊D ^ (1 / (Sstar + 1))⌋₊
    2 ≤ z₀ ∧ z₀ < z ∧
    Real.log D / Real.log (z₀ : ℝ) ≤ Sstar + 2 ∧
    16 * C₃ ≤ Real.log (z₀ : ℝ) ∧
    (1 / (Sstar + 2)) * Real.log (z : ℝ) ≤ Real.log (z₀ : ℝ) ∧
    Z_n ≤ z₀ ∧ Sstar ≤ Real.log D / Real.log (z₀ : ℝ) := by
  intro z₀
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hD_gt1 : 1 < D := lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < z)) hzD
  have hD_pos : 0 < D := by linarith only [hD_gt1]
  have hlogz_le_D : Real.log (z : ℝ) ≤ Real.log D := Real.log_le_log hz_pos hzD
  have hS1_pos : 0 < Sstar + 1 := by linarith only [hS10]
  have hS2_pos : 0 < Sstar + 2 := by linarith only [hS10]
  have h_mul_inv : ∀ a : ℝ, a ≤ (1 / (Sstar + 2)) * Real.log D ↔ (Sstar + 2) * a ≤ Real.log D := by
    intro a
    rw [show (1 / (Sstar + 2)) * Real.log D = Real.log D / (Sstar + 2) by ring, le_div_iff₀ hS2_pos]
    constructor <;> intro h <;> linarith only [h]
  have h_log_16 : (Sstar + 2) * 16 ≤ Real.log (z : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hS2_pos.le).trans hlog_S2
  have h_log_sq : (Sstar + 2) ^ 2 ≤ Real.log (z : ℝ) := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hS2_pos.le).trans hlog_S2
  have h_base_16 : 16 ≤ (1 / (Sstar + 2)) * Real.log D :=
    (h_mul_inv 16).mpr (h_log_16.trans hlogz_le_D)
  have h_base_C₃ : 16 * C₃ ≤ (1 / (Sstar + 2)) * Real.log D :=
    (h_mul_inv (16 * C₃)).mpr (hlog_C₃.trans hlogz_le_D)
  have h_base_Zn : Real.log (Z_n : ℝ) + 4 ≤ (1 / (Sstar + 2)) * Real.log D :=
    (h_mul_inv (Real.log (Z_n : ℝ) + 4)).mpr (hlog_Zn.trans hlogz_le_D)
  have hD1_16 : 16 ≤ D ^ (1 / (Sstar + 1)) := by
    have h2 : 16 ≤ Real.log (D ^ (1 / (Sstar + 1))) := by
      rw [Real.log_rpow hD_pos]
      have h_div : (1 / (Sstar + 2)) * Real.log D ≤ (1 / (Sstar + 1)) * Real.log D :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hS1_pos (by linarith only [hS10]))
          (Real.log_pos hD_gt1).le
      linarith only [h_base_16, h_div]
    have h3 : (16 : ℝ) ≤ Real.exp 16 := by linarith only [Real.add_one_le_exp (16 : ℝ)]
    exact h3.trans ((Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log (by positivity)))
  have hz₀_ge16 : 16 ≤ z₀ := Nat.le_floor hD1_16
  have hz₀_ge2 : 2 ≤ z₀ := by omega
  have hlogz₀_b := log_floor_rpow_bounds hD1_16
  have hz₀_ge_D : (1 / (Sstar + 2)) * Real.log D ≤ Real.log (z₀ : ℝ) := by
    have h1 : 1 / (z₀ : ℝ) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hz₀_ge16)
    have h_S2_D : (Sstar + 2) ^ 2 ≤ Real.log D := h_log_sq.trans hlogz_le_D
    have h_diff : (1 / (Sstar + 1)) * Real.log D - (1 / (Sstar + 2)) * Real.log D =
        Real.log D / ((Sstar + 1) * (Sstar + 2)) := by
      field_simp [hS1_pos.ne', hS2_pos.ne']; ring
    have h_lb : 1 / 16 ≤ Real.log D / ((Sstar + 1) * (Sstar + 2)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [h_S2_D, hS10]
    have h_rpow : Real.log (D ^ (1 / (Sstar + 1))) = (1 / (Sstar + 1)) * Real.log D :=
      Real.log_rpow hD_pos _
    linarith only [hlogz₀_b.1, h1, h_diff, h_lb, h_rpow]
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := by linarith only [h_base_16, hz₀_ge_D]
  have hz₀_lt_z : z₀ < z := by
    have hD_pow : D ≤ (z : ℝ) ^ Sstar := by
      have h1 : Real.log D ≤ Sstar * Real.log (z : ℝ) := (div_le_iff₀ hlogz_pos).mp hs_le
      rw [← Real.log_rpow hz_pos] at h1
      exact (Real.log_le_log_iff hD_pos (Real.rpow_pos_of_pos hz_pos _)).mp h1
    have hz_gt1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 1 < z)
    have h_exp_lt : Sstar / (Sstar + 1) < 1 := (div_lt_one hS1_pos).mpr (by linarith only [hS10])
    have h_lt : D ^ (1 / (Sstar + 1)) < (z : ℝ) := by
      calc D ^ (1 / (Sstar + 1)) ≤ ((z : ℝ) ^ Sstar) ^ (1 / (Sstar + 1)) :=
            Real.rpow_le_rpow hD_pos.le hD_pow (by positivity)
        _ = (z : ℝ) ^ (Sstar / (Sstar + 1)) := by
            rw [← Real.rpow_mul hz_pos.le]; congr 1; ring
        _ < (z : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hz_gt1 h_exp_lt
        _ = (z : ℝ) := Real.rpow_one _
    exact_mod_cast (Nat.floor_le (by positivity) : (z₀ : ℝ) ≤ D ^ (1 / (Sstar + 1))).trans_lt h_lt
  have hs₀_le : Real.log D / Real.log (z₀ : ℝ) ≤ Sstar + 2 := by
    rw [div_le_iff₀ hlogz₀_pos]
    have h1 := mul_le_mul_of_nonneg_left hz₀_ge_D hS2_pos.le
    have h_eq : (Sstar + 2) * ((1 / (Sstar + 2)) * Real.log D) = Real.log D := by
      field_simp [hS2_pos.ne']
    linarith only [h1, h_eq]
  have hs₀_ge : Sstar ≤ Real.log D / Real.log (z₀ : ℝ) := by
    rw [le_div_iff₀ hlogz₀_pos]
    have h_le : Real.log (z₀ : ℝ) ≤ (1 / (Sstar + 1)) * Real.log D := by
      simpa only [Real.log_rpow hD_pos] using hlogz₀_b.2
    have h1 := mul_le_mul_of_nonneg_left h_le hS1_pos.le
    have h_eq : (Sstar + 1) * ((1 / (Sstar + 1)) * Real.log D) = Real.log D := by
      field_simp [hS1_pos.ne']
    have h_s1 : Sstar * Real.log (z₀ : ℝ) ≤ (Sstar + 1) * Real.log (z₀ : ℝ) := by
      linarith only [hlogz₀_pos]
    linarith only [h1, h_eq, h_s1]
  have hlogz₀_C₃ : 16 * C₃ ≤ Real.log (z₀ : ℝ) := h_base_C₃.trans hz₀_ge_D
  have hlogz₀_ge_z : (1 / (Sstar + 2)) * Real.log (z : ℝ) ≤ Real.log (z₀ : ℝ) :=
    (mul_le_mul_of_nonneg_left hlogz_le_D (by positivity)).trans hz₀_ge_D
  have hZn_le_z₀ : Z_n ≤ z₀ := by
    have h1 : Real.log (Z_n : ℝ) + 4 ≤ Real.log (z₀ : ℝ) := h_base_Zn.trans hz₀_ge_D
    have hZn_pos : (0 : ℝ) < (Z_n : ℝ) := by exact_mod_cast (by omega : 0 < Z_n)
    have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
    exact_mod_cast (Real.log_le_log_iff hZn_pos hz₀_pos).mp (by linarith only [h1])
  exact ⟨hz₀_ge2, hz₀_lt_z, hs₀_le, hlogz₀_C₃, hlogz₀_ge_z, hZn_le_z₀, hs₀_ge⟩

private lemma lemma5_mid_wrap
    {C₃ K A₁ ρ δ_mid δ' Sstar : ℝ} (hC₃_ge1 : 1 ≤ C₃) (hK2 : 2 ≤ K)
    (hC₃_ub : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (h_ex_univ : ∀ z : ℕ, 2 ≤ z → ∀ D : ℝ,
      ((z : ℝ) ≤ D → excessPlus D z ≤ K * (riPhiUpper (Real.log D / Real.log (z : ℝ)) - 1)) ∧
      ((z : ℝ) ^ 2 ≤ D → excessMinus D z ≤ K * (1 - riPhiLower (Real.log D / Real.log (z : ℝ)))))
    (hA₁ : 0 ≤ A₁) (hρ_nn : 0 ≤ ρ) (hρ_le1 : ρ ≤ 1) (hδ_mid : 0 < δ_mid)
    (hδ' : δ' = δ_mid / (16 * (Sstar + 2))) (hS10 : 10 ≤ Sstar)
    (h_tail_S : (K / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (Sstar - 4)) ≤ δ_mid / (16 * (Sstar + 2)))
    {Z_n : ℕ} (hZn2 : 2 ≤ Z_n)
    (h_ih : ∀ w : ℕ, Z_n ≤ w → ∀ D : ℝ,
      ((w : ℝ) ≤ D → excessPlus D w ≤ A₁ * ρ * uPlus (Real.log D / Real.log (w : ℝ)) + δ') ∧
      ((w : ℝ) ^ 2 ≤ D → excessMinus D w ≤ A₁ * ρ * uMinus (Real.log D / Real.log (w : ℝ)) + δ'))
    {z : ℕ} (hz2 : 2 ≤ z)
    (hlog_Zn : (Sstar + 2) * (Real.log (Z_n : ℝ) + 4) ≤ Real.log (z : ℝ))
    (hlog_C₃ : (Sstar + 2) * (16 * C₃) ≤ Real.log (z : ℝ))
    (hlog_S2 : (Sstar + 2) * max 16 (Sstar + 2) ≤ Real.log (z : ℝ))
    (hlog_err : 8 * C₃ * (3 * (Sstar + 2) ^ 2 + 55 + A₁ * (3 + 3 * (Sstar + 2) ^ 2)) / δ_mid ≤
      Real.log (z : ℝ))
    (D : ℝ) :
    ((z : ℝ) ≤ D → 3 ≤ Real.log D / Real.log (z : ℝ) →
      excessPlus D z ≤ A₁ * ((91 / 100 : ℝ) * ρ) * uPlus (Real.log D / Real.log (z : ℝ)) + δ_mid) ∧
    ((z : ℝ) ^ 2 ≤ D →
      excessMinus D z ≤ A₁ * ((91 / 100 : ℝ) * ρ) * uMinus (Real.log D / Real.log (z : ℝ)) + δ_mid) := by
  have hK : 0 ≤ K := by linarith only [hK2]
  have hS2_pos : 0 < Sstar + 2 := by linarith only [hS10]
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  let errC : ℝ := 3 * (Sstar + 2) ^ 2 + 55 + A₁ * (3 + 3 * (Sstar + 2) ^ 2)
  have h_err_mid : errC * (C₃ / Real.log (z : ℝ)) ≤ δ_mid / 8 := by
    have h1 : 8 * C₃ * errC / δ_mid ≤ Real.log (z : ℝ) := hlog_err
    rw [div_le_iff₀ hδ_mid] at h1
    calc errC * (C₃ / Real.log (z : ℝ)) = (C₃ * errC) / Real.log (z : ℝ) := by ring
      _ ≤ δ_mid / 8 := by rw [div_le_div_iff₀ hlogz_pos (by norm_num)]; linarith only [h1]
  constructor
  · intro hzD hs3
    by_cases hsS : Sstar ≤ Real.log D / Real.log (z : ℝ)
    · have h_tail := (lemma5_tail_bound hK hS10 h_tail_S h_ex_univ hz2 hsS).1 hzD
      have h_sub : δ_mid / (16 * (Sstar + 2)) ≤ δ_mid :=
        div_le_self hδ_mid.le (by linarith only [hS10])
      have h_term_nn : 0 ≤ A₁ * ((91 / 100 : ℝ) * ρ) * uPlus (Real.log D / Real.log (z : ℝ)) := by
        have := uPlus_pos (by linarith only [hs3]); positivity
      linarith only [h_tail, h_sub, h_term_nn]
    · have hs_lt : Real.log D / Real.log (z : ℝ) < Sstar := lt_of_not_ge hsS
      obtain ⟨hz₀_ge2, hz₀_lt_z, hs₀_le, hlogz₀_C₃, hlogz₀_ge, hZn_le, hs₀_ge⟩ :=
        lemma5_mid_prep hS10 hZn2 hz2 hlog_Zn hlog_C₃ hlog_S2 hzD hs_lt.le
      set z₀ := ⌊D ^ (1 / (Sstar + 1))⌋₊
      have hD_gt1 : 1 < D := lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < z)) hzD
      have hz₀D : (z₀ : ℝ) ≤ D := (by exact_mod_cast hz₀_lt_z.le : (z₀ : ℝ) ≤ (z : ℝ)).trans hzD
      have hex_z₀ : excessPlus D z₀ ≤ δ_mid / (16 * (Sstar + 2)) :=
        (lemma5_tail_bound hK hS10 h_tail_S h_ex_univ hz₀_ge2 hs₀_ge).1 hz₀D
      have h_ih_p : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
          excessMinus (D / (p : ℝ)) p ≤
            A₁ * ρ * uMinus (Real.log (D / (p : ℝ)) / Real.log (p : ℝ)) + δ' := by
        intro p hp
        have hp_mem := Finset.mem_sdiff.mp hp
        have hp_lt_z : p < z := (Nat.mem_primesBelow.mp hp_mem.1).1
        have hp_prime := (Nat.mem_primesBelow.mp hp_mem.1).2
        have hp_ge_z₀ : z₀ ≤ p := by
          by_contra hlt; exact hp_mem.2 (Nat.mem_primesBelow.mpr ⟨lt_of_not_ge hlt, hp_prime⟩)
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
        have hz3_le_D : (z : ℝ) ^ 3 ≤ D := by
          have h1 : Real.log ((z : ℝ) ^ 3) ≤ Real.log D := by
            rw [Real.log_pow]; norm_num; exact (le_div_iff₀ hlogz_pos).mp hs3
          exact (Real.log_le_log_iff (by positivity) (by linarith only [hD_gt1])).mp h1
        have hp3_le_D : (p : ℝ) ^ 3 ≤ D :=
          (pow_le_pow_left₀ hp_pos.le (by exact_mod_cast hp_lt_z.le) 3).trans hz3_le_D
        have hp2_le_Dp : (p : ℝ) ^ 2 ≤ D / (p : ℝ) := by
          rw [le_div_iff₀ hp_pos]; linarith only [hp3_le_D]
        exact (h_ih p (hZn_le.trans hp_ge_z₀) (D / (p : ℝ))).2 hp2_le_Dp
      have h_err_p : (3 * (Sstar + 2) ^ 2 + 25 + A₁ * ρ * (1 + (Sstar + 2) ^ 2)) *
          (C₃ / Real.log (z : ℝ)) ≤ δ_mid / 8 := by
        have h_le : 3 * (Sstar + 2) ^ 2 + 25 + A₁ * ρ * (1 + (Sstar + 2) ^ 2) ≤ errC := by
          dsimp [errC]
          have h_mul : A₁ * ρ * (1 + (Sstar + 2) ^ 2) ≤ A₁ * (3 + 3 * (Sstar + 2) ^ 2) :=
            mul_le_mul (mul_le_of_le_one_right hA₁ hρ_le1) (by nlinarith only [hS10]) (by positivity) hA₁
          linarith only [h_mul]
        have hC_nn : 0 ≤ C₃ / Real.log (z : ℝ) := div_nonneg (by linarith only [hC₃_ge1]) hlogz_pos.le
        exact (mul_le_mul_of_nonneg_right h_le hC_nn).trans h_err_mid
      have h_step := lemma5_step_mid_plus_core hC₃_ge1 hC₃_ub hA₁ hρ_nn hδ_mid hδ'.le hS10
        hz₀_ge2 hz₀_lt_z hzD hs3 hs_lt.le hs₀_le hlogz₀_C₃ hlogz₀_ge hex_z₀ h_ih_p h_err_p
      linarith only [h_step, hδ_mid]
  · intro hz2D
    have hs2 : 2 ≤ Real.log D / Real.log (z : ℝ) := by
      rw [le_div_iff₀ hlogz_pos]
      calc 2 * Real.log (z : ℝ) = Real.log ((z : ℝ) ^ 2) := by rw [Real.log_pow]; ring
        _ ≤ Real.log D := Real.log_le_log (by positivity) hz2D
    by_cases hsS : Sstar ≤ Real.log D / Real.log (z : ℝ)
    · have h_tail := (lemma5_tail_bound hK hS10 h_tail_S h_ex_univ hz2 hsS).2 hz2D
      have h_sub : δ_mid / (16 * (Sstar + 2)) ≤ δ_mid :=
        div_le_self hδ_mid.le (by linarith only [hS10])
      have h_term_nn : 0 ≤ A₁ * ((91 / 100 : ℝ) * ρ) * uMinus (Real.log D / Real.log (z : ℝ)) :=
        mul_nonneg (by positivity) (Real.exp_pos _).le
      linarith only [h_tail, h_sub, h_term_nn]
    · have hs_lt : Real.log D / Real.log (z : ℝ) < Sstar := lt_of_not_ge hsS
      have hz_ge1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
      have hzD : (z : ℝ) ≤ D := (le_self_pow₀ hz_ge1 (by norm_num)).trans hz2D
      obtain ⟨hz₀_ge2, hz₀_lt_z, hs₀_le, hlogz₀_C₃, hlogz₀_ge, hZn_le, hs₀_ge⟩ :=
        lemma5_mid_prep hS10 hZn2 hz2 hlog_Zn hlog_C₃ hlog_S2 hzD hs_lt.le
      set z₀ := ⌊D ^ (1 / (Sstar + 1))⌋₊
      have hz₀_le_z : (z₀ : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz₀_lt_z.le
      have hz₀2D : (z₀ : ℝ) ^ 2 ≤ D := (pow_le_pow_left₀ (by positivity) hz₀_le_z 2).trans hz2D
      have hex_z₀ : excessMinus D z₀ ≤ δ_mid / (16 * (Sstar + 2)) :=
        (lemma5_tail_bound hK hS10 h_tail_S h_ex_univ hz₀_ge2 hs₀_ge).2 hz₀2D
      have h_ih_p : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
          excessPlus (D / (p : ℝ)) p ≤
            A₁ * ρ * uPlus (Real.log (D / (p : ℝ)) / Real.log (p : ℝ)) + δ' := by
        intro p hp
        have hp_mem := Finset.mem_sdiff.mp hp
        have hp_lt_z : p < z := (Nat.mem_primesBelow.mp hp_mem.1).1
        have hp_prime := (Nat.mem_primesBelow.mp hp_mem.1).2
        have hp_ge_z₀ : z₀ ≤ p := by
          by_contra hlt; exact hp_mem.2 (Nat.mem_primesBelow.mpr ⟨lt_of_not_ge hlt, hp_prime⟩)
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
        have hp2_le_D : (p : ℝ) ^ 2 ≤ D :=
          (pow_le_pow_left₀ hp_pos.le (by exact_mod_cast hp_lt_z.le) 2).trans hz2D
        have hp_le_Dp : (p : ℝ) ≤ D / (p : ℝ) := by
          rw [le_div_iff₀ hp_pos]; linarith only [hp2_le_D]
        exact (h_ih p (hZn_le.trans hp_ge_z₀) (D / (p : ℝ))).1 hp_le_Dp
      have h_err_p : (2 * (Sstar + 2) ^ 2 + 55 + A₁ * ρ * (3 + 3 * (Sstar + 2) ^ 2)) *
          (C₃ / Real.log (z : ℝ)) ≤ δ_mid / 8 := by
        have h_le : 2 * (Sstar + 2) ^ 2 + 55 + A₁ * ρ * (3 + 3 * (Sstar + 2) ^ 2) ≤ errC := by
          dsimp [errC]
          have h_mul : A₁ * ρ * (3 + 3 * (Sstar + 2) ^ 2) ≤ A₁ * (3 + 3 * (Sstar + 2) ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA₁ hρ_le1) (by positivity)
          nlinarith only [h_mul, hS10]
        have hC_nn : 0 ≤ C₃ / Real.log (z : ℝ) := div_nonneg (by linarith only [hC₃_ge1]) hlogz_pos.le
        exact (mul_le_mul_of_nonneg_right h_le hC_nn).trans h_err_mid
      have h_step := lemma5_step_mid_minus_core hC₃_ge1 hC₃_ub hA₁ hρ_nn hδ_mid hδ'.le hS10
        hz₀_ge2 hz₀_lt_z hz2D hs2 hs_lt.le hs₀_le hlogz₀_C₃ hlogz₀_ge hex_z₀ h_ih_p h_err_p
      linarith only [h_step, hδ_mid]

private lemma lemma5_low_wrap
    {C₃ K A₁ ρ' δ L_mid : ℝ} (hC₃_ge1 : 1 ≤ C₃) (hK2 : 2 ≤ K)
    (hC₃_ub : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (h_univ : ∀ z : ℕ, 2 ≤ z → ∀ D : ℝ,
      ((z : ℝ) ≤ D → deltaPlus D z ≤ K * (riPhiUpper (Real.log D / Real.log (z : ℝ)) - 1)) ∧
      ((z : ℝ) ^ 2 ≤ D → deltaMinus D z ≤ K * (1 - riPhiLower (Real.log D / Real.log (z : ℝ)))))
    (hA₁ : 0 ≤ A₁) (hρ' : 0 ≤ ρ') (hδ : 0 < δ)
    (h_mid_plus : ∀ w : ℕ, 2 ≤ w → L_mid ≤ Real.log (w : ℝ) → ∀ D : ℝ,
      (w : ℝ) ≤ D → 3 ≤ Real.log D / Real.log (w : ℝ) →
      excessPlus D w ≤ A₁ * ρ' * uPlus (Real.log D / Real.log (w : ℝ)) + δ / 16)
    {z : ℕ} (hz2 : 2 ≤ z)
    (hlog64 : 64 ≤ Real.log (z : ℝ))
    (hlog_Lmid : 4 * L_mid ≤ Real.log (z : ℝ))
    (hlog_C₃ : 4 * (16 * C₃) ≤ Real.log (z : ℝ))
    (hlog_err1 : 16 * (16 + 4 * A₁ * ρ') * C₃ / δ ≤ Real.log (z : ℝ))
    (hlog_err2 : 12 * (3 + 10 * K) / δ ≤ Real.log (z : ℝ))
    {D : ℝ} (hzD : (z : ℝ) ≤ D) (hs3_lt : Real.log D / Real.log (z : ℝ) < 3) :
    excessPlus D z ≤ A₁ * ρ' * uPlus (Real.log D / Real.log (z : ℝ)) + δ := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hD_gt1 : 1 < D := lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < z)) hzD
  have hD_pos : 0 < D := by linarith only [hD_gt1]
  have hlogz_le_D : Real.log (z : ℝ) ≤ Real.log D := Real.log_le_log hz_pos hzD
  have hD13_16 : 16 ≤ D ^ (1 / 3 : ℝ) := by
    have h1 : 16 ≤ (1 / 3 : ℝ) * Real.log D := by linarith only [hlog64, hlogz_le_D]
    have h2 : 16 ≤ Real.log (D ^ (1 / 3 : ℝ)) := by rw [Real.log_rpow hD_pos]; exact h1
    have h3 : (16 : ℝ) ≤ Real.exp 16 := by linarith only [Real.add_one_le_exp (16 : ℝ)]
    exact h3.trans ((Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log (by positivity)))
  set z₂ := ⌊D ^ (1 / 3 : ℝ)⌋₊
  have hz₂_ge16 : 16 ≤ z₂ := Nat.le_floor hD13_16
  have hz₂_ge2 : 2 ≤ z₂ := by omega
  have hz₂_pos : (0 : ℝ) < (z₂ : ℝ) := by exact_mod_cast (by omega : 0 < z₂)
  have hz₂_ub : (z₂ : ℝ) ≤ D ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hz₂_lb : D ^ (1 / 3 : ℝ) < (z₂ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hz₂_lt_z : z₂ < z := by
    have hD_lt_z3 : D < (z : ℝ) ^ 3 := by
      have h1 : Real.log D < Real.log ((z : ℝ) ^ 3) := by
        rw [Real.log_pow]; norm_num; exact (div_lt_iff₀ hlogz_pos).mp hs3_lt
      exact (Real.log_lt_log_iff hD_pos (by positivity)).mp h1
    have h1 : D ^ (1 / 3 : ℝ) < (z : ℝ) := by
      calc D ^ (1 / 3 : ℝ) < ((z : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
            Real.rpow_lt_rpow hD_pos.le hD_lt_z3 (by positivity)
        _ = (z : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]; norm_num
    exact_mod_cast hz₂_ub.trans_lt h1
  have hlogz₂_b := log_floor_rpow_bounds hD13_16
  have hlogz₂_lb : (1 / 3 : ℝ) * Real.log D - 1 / (z₂ : ℝ) ≤ Real.log (z₂ : ℝ) := by
    simpa only [Real.log_rpow hD_pos] using hlogz₂_b.1
  have hlogz₂_ge_D : (1 / 4 : ℝ) * Real.log D ≤ Real.log (z₂ : ℝ) := by
    have h1 : 1 / (z₂ : ℝ) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hz₂_ge16)
    have h2 : 16 ≤ (1 / 4 : ℝ) * Real.log D := by linarith only [hlog64, hlogz_le_D]
    have h3 : 1 / 16 ≤ (1 / 12 : ℝ) * Real.log D := by linarith only [h2]
    linarith only [hlogz₂_lb, h1, h3]
  have hlogz₂_pos : 0 < Real.log (z₂ : ℝ) := by linarith only [hlog64, hlogz_le_D, hlogz₂_ge_D]
  have hlogz₂_C₃ : 16 * C₃ ≤ Real.log (z₂ : ℝ) := by linarith only [hlog_C₃, hlogz_le_D, hlogz₂_ge_D]
  have hlogz₂_Lmid : L_mid ≤ Real.log (z₂ : ℝ) := by linarith only [hlog_Lmid, hlogz_le_D, hlogz₂_ge_D]
  have hs₂_ge3 : 3 ≤ Real.log D / Real.log (z₂ : ℝ) := by
    rw [le_div_iff₀ hlogz₂_pos]
    have h_le : Real.log (z₂ : ℝ) ≤ (1 / 3 : ℝ) * Real.log D := by
      simpa only [Real.log_rpow hD_pos] using hlogz₂_b.2
    linarith only [h_le]
  have hs₂_le4 : Real.log D / Real.log (z₂ : ℝ) ≤ 4 := by
    rw [div_le_iff₀ hlogz₂_pos]; linarith only [hlogz₂_ge_D]
  have hz₂D : (z₂ : ℝ) ≤ D := (by exact_mod_cast hz₂_lt_z.le : (z₂ : ℝ) ≤ (z : ℝ)).trans hzD
  have h_ex_z₂ := h_mid_plus z₂ hz₂_ge2 hlogz₂_Lmid D hz₂D hs₂_ge3
  have h_err_log : (16 + 4 * A₁ * ρ') * (C₃ / Real.log (z₂ : ℝ)) ≤ δ / 4 := by
    rw [div_le_iff₀ hδ] at hlog_err1
    have h2 : 4 * (16 + 4 * A₁ * ρ') * C₃ ≤ δ * Real.log (z₂ : ℝ) := by
      nlinarith only [hlog_err1, hlogz_le_D, hlogz₂_ge_D, hδ]
    calc (16 + 4 * A₁ * ρ') * (C₃ / Real.log (z₂ : ℝ))
        = ((16 + 4 * A₁ * ρ') * C₃) / Real.log (z₂ : ℝ) := by ring
      _ ≤ δ / 4 := by rw [div_le_div_iff₀ hlogz₂_pos (by norm_num)]; linarith only [h2]
  have h_err_z₂ : (3 + 10 * K) * (1 / (z₂ : ℝ)) ≤ δ / 4 := by
    have hlog_inv_z₂ : 1 / (z₂ : ℝ) ≤ 3 / Real.log (z : ℝ) := by
      have hz13_pos : (0 : ℝ) < (z : ℝ) ^ (1 / 3 : ℝ) := by positivity
      have h_lt : (z : ℝ) ^ (1 / 3 : ℝ) - 1 < (z₂ : ℝ) := by
        have h1 : (z : ℝ) ^ (1 / 3 : ℝ) ≤ D ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hz_pos.le hzD (by norm_num)
        linarith only [h1, hz₂_lb]
      have hlog_z13 : Real.log (z : ℝ) ≤ 3 * ((z : ℝ) ^ (1 / 3 : ℝ) - 1) := by
        have h1 : Real.log ((z : ℝ) ^ (1 / 3 : ℝ)) ≤ (z : ℝ) ^ (1 / 3 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos hz13_pos
        rw [Real.log_rpow hz_pos] at h1; linarith only [h1]
      rw [div_le_div_iff₀ hz₂_pos hlogz_pos]; linarith only [h_lt, hlog_z13]
    rw [div_le_iff₀ hδ] at hlog_err2
    have h2 : 3 / Real.log (z : ℝ) ≤ δ / (4 * (3 + 10 * K)) := by
      rw [div_le_div_iff₀ hlogz_pos (by positivity)]; linarith only [hlog_err2]
    calc (3 + 10 * K) * (1 / (z₂ : ℝ))
        ≤ (3 + 10 * K) * (3 / Real.log (z : ℝ)) := mul_le_mul_of_nonneg_left hlog_inv_z₂ (by positivity)
      _ ≤ (3 + 10 * K) * (δ / (4 * (3 + 10 * K))) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = δ / 4 := by field_simp [(by positivity : (0 : ℝ) < 3 + 10 * K).ne']
  exact lemma5_step_low_plus_core hC₃_ge1 hK2 hC₃_ub h_univ hA₁ hρ' hδ hz₂_ge2 hz₂_lt_z hzD
    hs3_lt hz₂_ub hz₂_lb hlogz₂_C₃ hlogz₂_lb hs₂_ge3 hs₂_le4 h_ex_z₂ h_err_log h_err_z₂

private lemma lemma5_induction {C₃ K : ℝ} (hC₃_ge1 : 1 ≤ C₃) (hK2 : 2 ≤ K)
    (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (h_univ : ∀ z : ℕ, 2 ≤ z → ∀ D : ℝ,
      ((z : ℝ) ≤ D → deltaPlus D z ≤ K * (riPhiUpper (Real.log D / Real.log (z : ℝ)) - 1)) ∧
      ((z : ℝ) ^ 2 ≤ D → deltaMinus D z ≤ K * (1 - riPhiLower (Real.log D / Real.log (z : ℝ)))))
    (h_ex_univ : ∀ z : ℕ, 2 ≤ z → ∀ D : ℝ,
      ((z : ℝ) ≤ D → excessPlus D z ≤ K * (riPhiUpper (Real.log D / Real.log (z : ℝ)) - 1)) ∧
      ((z : ℝ) ^ 2 ≤ D → excessMinus D z ≤ K * (1 - riPhiLower (Real.log D / Real.log (z : ℝ))))) :
    ∀ n : ℕ, ∀ δ : ℝ, 0 < δ →
      ∃ Z : ℕ, 2 ≤ Z ∧ ∀ z : ℕ, Z ≤ z → ∀ D : ℝ,
        ((z : ℝ) ≤ D →
          excessPlus D z ≤ (3 * K * Real.exp 4) * (91 / 100 : ℝ) ^ n *
            uPlus (Real.log D / Real.log (z : ℝ)) + δ) ∧
        ((z : ℝ) ^ 2 ≤ D →
          excessMinus D z ≤ (3 * K * Real.exp 4) * (91 / 100 : ℝ) ^ n *
            uMinus (Real.log D / Real.log (z : ℝ)) + δ) := by
  let A₁ : ℝ := 3 * K * Real.exp 4
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hK : 0 ≤ K := by linarith only [hK2]
  have hC₃_ub : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)) :=
    fun w z hw hwz ↦ (hC₃ w z hw hwz).2
  intro n
  induction n with
  | zero =>
    intro δ hδ
    refine ⟨2, le_rfl, fun z hz2 D ↦ ?_⟩
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    constructor
    · intro hzD
      have hs1 : 1 ≤ Real.log D / Real.log (z : ℝ) := by
        rw [le_div_iff₀ hlogz_pos, one_mul]; exact Real.log_le_log hz_pos hzD
      have h1 := (h_ex_univ z hz2 D).1 hzD
      have h2 := mul_le_mul_of_nonneg_left (riPhiUpper_sub_one_le_exp4_uPlus hs1) hK
      have h_eq : K * (3 * Real.exp 4 * uPlus (Real.log D / Real.log (z : ℝ))) =
          A₁ * (91 / 100 : ℝ) ^ 0 * uPlus (Real.log D / Real.log (z : ℝ)) := by
        dsimp [A₁]; ring
      linarith only [h1, h2, h_eq, hδ]
    · intro hz2D
      have hs2 : 2 ≤ Real.log D / Real.log (z : ℝ) := by
        rw [le_div_iff₀ hlogz_pos]
        calc 2 * Real.log (z : ℝ) = Real.log ((z : ℝ) ^ 2) := by rw [Real.log_pow]; ring
          _ ≤ Real.log D := Real.log_le_log (by positivity) hz2D
      have h1 := (h_ex_univ z hz2 D).2 hz2D
      have h2 := mul_le_mul_of_nonneg_left (one_sub_riPhiLower_le_exp4_uMinus hs2) hK
      have h_eq : K * (3 * Real.exp 4 * uMinus (Real.log D / Real.log (z : ℝ))) =
          A₁ * (91 / 100 : ℝ) ^ 0 * uMinus (Real.log D / Real.log (z : ℝ)) := by
        dsimp [A₁]; ring
      linarith only [h1, h2, h_eq, hδ]
  | succ n ih =>
    intro δ hδ
    let δ_mid : ℝ := δ / 16
    have hδ_mid : 0 < δ_mid := by dsimp [δ_mid]; positivity
    obtain ⟨Sstar, hS10, h_tail_S⟩ := lemma5_choose_Sstar hK2 hδ_mid
    let δ' : ℝ := δ_mid / (16 * (Sstar + 2))
    have hδ' : 0 < δ' := by positivity
    obtain ⟨Z_n, hZn2, h_ih⟩ := ih δ' hδ'
    let ρ : ℝ := (91 / 100 : ℝ) ^ n
    have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; positivity
    have hρ_le1 : ρ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    let errC : ℝ := 3 * (Sstar + 2) ^ 2 + 55 + A₁ * (3 + 3 * (Sstar + 2) ^ 2)
    let L_mid : ℝ := max ((Sstar + 2) * (max (Real.log (Z_n : ℝ) + 4) (max (16 * C₃) (max 16 (Sstar + 2)))))
      (8 * C₃ * errC / δ_mid)
    have h_mid : ∀ w : ℕ, 2 ≤ w → L_mid ≤ Real.log (w : ℝ) → ∀ D : ℝ,
        ((w : ℝ) ≤ D → 3 ≤ Real.log D / Real.log (w : ℝ) →
          excessPlus D w ≤ A₁ * ((91 / 100 : ℝ) * ρ) * uPlus (Real.log D / Real.log (w : ℝ)) + δ_mid) ∧
        ((w : ℝ) ^ 2 ≤ D →
          excessMinus D w ≤ A₁ * ((91 / 100 : ℝ) * ρ) * uMinus (Real.log D / Real.log (w : ℝ)) + δ_mid) := by
      intro w hw2 hlog_L D
      have hlog_p1 : (Sstar + 2) * (max (Real.log (Z_n : ℝ) + 4) (max (16 * C₃) (max 16 (Sstar + 2)))) ≤
          Real.log (w : ℝ) := (le_max_left _ _).trans hlog_L
      have hlog_Zn : (Sstar + 2) * (Real.log (Z_n : ℝ) + 4) ≤ Real.log (w : ℝ) :=
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith only [hS10])).trans hlog_p1
      have hlog_C₃ : (Sstar + 2) * (16 * C₃) ≤ Real.log (w : ℝ) :=
        (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _))
          (by linarith only [hS10])).trans hlog_p1
      have hlog_S2 : (Sstar + 2) * max 16 (Sstar + 2) ≤ Real.log (w : ℝ) :=
        (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _))
          (by linarith only [hS10])).trans hlog_p1
      have hlog_err : 8 * C₃ * errC / δ_mid ≤ Real.log (w : ℝ) := (le_max_right _ _).trans hlog_L
      exact lemma5_mid_wrap hC₃_ge1 hK2 hC₃_ub h_ex_univ hA₁ hρ_nn hρ_le1 hδ_mid rfl hS10
        h_tail_S hZn2 h_ih hw2 hlog_Zn hlog_C₃ hlog_S2 hlog_err D
    let ρ' : ℝ := (91 / 100 : ℝ) ^ (n + 1)
    have hρ'_eq : ρ' = (91 / 100 : ℝ) * ρ := by dsimp [ρ', ρ]; ring
    have hρ'_nn : 0 ≤ ρ' := by dsimp [ρ']; positivity
    let L_final : ℝ := max (max (4 * L_mid) (4 * (16 * C₃)))
      (max 64 (max (16 * (16 + 4 * A₁ * ρ') * C₃ / δ) (12 * (3 + 10 * K) / δ)))
    have hL_mid_4 : 4 * L_mid ≤ L_final := (le_max_left _ _).trans (le_max_left _ _)
    have hL_C₃_4 : 4 * (16 * C₃) ≤ L_final := (le_max_right _ _).trans (le_max_left _ _)
    have hL_64 : 64 ≤ L_final := (le_max_left _ _).trans (le_max_right _ _)
    have hL_err1 : 16 * (16 + 4 * A₁ * ρ') * C₃ / δ ≤ L_final :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hL_err2 : 12 * (3 + 10 * K) / δ ≤ L_final :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hL_mid_pos : 0 < L_mid := by
      have h1 : (Sstar + 2) * max 16 (Sstar + 2) ≤ L_mid :=
        (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _))
          (by linarith only [hS10])).trans (le_max_left _ _)
      have h2 : (Sstar + 2) * 16 ≤ (Sstar + 2) * max 16 (Sstar + 2) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith only [hS10])
      linarith only [h1, h2, hS10]
    let Z : ℕ := Nat.ceil (Real.exp L_final) + 2
    refine ⟨Z, by omega, fun z hzZ D ↦ ?_⟩
    have hlogz_Lf : L_final ≤ Real.log (z : ℝ) := by
      have h1 : Real.exp L_final ≤ (z : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp L_final) ≤ z))
      exact (by rw [Real.log_exp] : L_final ≤ Real.log (Real.exp L_final)).trans
        (Real.log_le_log (Real.exp_pos _) h1)
    have hz2 : 2 ≤ z := by omega
    have hlog_Lmid : L_mid ≤ Real.log (z : ℝ) :=
      (by linarith only [hL_mid_pos, hL_mid_4] : L_mid ≤ L_final).trans hlogz_Lf
    have h_mid_z := h_mid z hz2 hlog_Lmid D
    rw [← hρ'_eq] at h_mid_z
    constructor
    · intro hzD
      by_cases hs3 : 3 ≤ Real.log D / Real.log (z : ℝ)
      · exact (h_mid_z.1 hzD hs3).trans (by dsimp [δ_mid]; linarith only [hδ])
      · have h_mp : ∀ w : ℕ, 2 ≤ w → L_mid ≤ Real.log (w : ℝ) → ∀ D' : ℝ,
            (w : ℝ) ≤ D' → 3 ≤ Real.log D' / Real.log (w : ℝ) →
            excessPlus D' w ≤ A₁ * ρ' * uPlus (Real.log D' / Real.log (w : ℝ)) + δ / 16 := by
          intro w hw2 hwL D' hwD' hsw3
          have h1 := (h_mid w hw2 hwL D').1 hwD' hsw3
          rwa [← hρ'_eq] at h1
        exact lemma5_low_wrap hC₃_ge1 hK2 hC₃_ub h_univ hA₁ hρ'_nn hδ h_mp hz2
          (hL_64.trans hlogz_Lf) (hL_mid_4.trans hlogz_Lf) (hL_C₃_4.trans hlogz_Lf)
          (hL_err1.trans hlogz_Lf) (hL_err2.trans hlogz_Lf) hzD (lt_of_not_ge hs3)
    · intro hz2D
      exact (h_mid_z.2 hz2D).trans (by dsimp [δ_mid]; linarith only [hδ])

/-- **A2_01e2.2 (Rosser–Iwaniec Linear-Sieve Main-Term Barrier Bounds)**:
For every `ε > 0`, for all sufficiently large `z` and all `D : ℝ`:
- if `z ≤ D`, then `G⁺(D, z) ≤ V(z) * (Φ⁺(log D / log z) + ε)`;
- if `z^2 ≤ D`, then `V(z) * (Φ⁻(log D / log z) - ε) ≤ G⁻(D, z)`. -/
theorem riMain_asymptotic_barrier_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ Z₀ : ℕ, 2 ≤ Z₀ ∧ ∀ z : ℕ, Z₀ ≤ z → ∀ D : ℝ,
      ((z : ℝ) ≤ D →
        riMainUpper D z ≤ mertensProd z * (riPhiUpper (Real.log D / Real.log (z : ℝ)) + ε)) ∧
      ((z : ℝ) ^ 2 ≤ D →
        mertensProd z * (riPhiLower (Real.log D / Real.log (z : ℝ)) - ε) ≤ riMainLower D z) := by
  obtain ⟨C₃, hC₃_ge1, hC₃⟩ := exists_mertensRatio_const
  obtain ⟨K, hK2, h_univ⟩ := universal_fundamental_lemma
  obtain ⟨K', hK'2, h_ex_univ⟩ := excess_universal_bound
  let K₀ : ℝ := max K K'
  have hK₀2 : 2 ≤ K₀ := le_trans hK2 (le_max_left _ _)
  have h_univ₀ : ∀ z : ℕ, 2 ≤ z → ∀ D : ℝ,
      ((z : ℝ) ≤ D → deltaPlus D z ≤ K₀ * (riPhiUpper (Real.log D / Real.log (z : ℝ)) - 1)) ∧
      ((z : ℝ) ^ 2 ≤ D → deltaMinus D z ≤ K₀ * (1 - riPhiLower (Real.log D / Real.log (z : ℝ)))) := by
    intro z hz D
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    constructor
    · intro hzD
      have hs1 : 1 ≤ Real.log D / Real.log (z : ℝ) := by
        rw [le_div_iff₀ hlogz_pos, one_mul]; exact Real.log_le_log hz_pos hzD
      exact ((h_univ z hz D).1 hzD).trans
        (mul_le_mul_of_nonneg_right (le_max_left K K') (riPhiUpper_sub_one_pos hs1).le)
    · intro hz2D
      have hs2 : 2 ≤ Real.log D / Real.log (z : ℝ) := by
        rw [le_div_iff₀ hlogz_pos]
        calc 2 * Real.log (z : ℝ) = Real.log ((z : ℝ) ^ 2) := by rw [Real.log_pow]; ring
          _ ≤ Real.log D := Real.log_le_log (by positivity) hz2D
      exact ((h_univ z hz D).2 hz2D).trans
        (mul_le_mul_of_nonneg_right (le_max_left K K') (one_sub_riPhiLower_pos hs2).le)
  have h_ex_univ₀ : ∀ z : ℕ, 2 ≤ z → ∀ D : ℝ,
      ((z : ℝ) ≤ D → excessPlus D z ≤ K₀ * (riPhiUpper (Real.log D / Real.log (z : ℝ)) - 1)) ∧
      ((z : ℝ) ^ 2 ≤ D → excessMinus D z ≤ K₀ * (1 - riPhiLower (Real.log D / Real.log (z : ℝ)))) := by
    intro z hz D
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    constructor
    · intro hzD
      have hs1 : 1 ≤ Real.log D / Real.log (z : ℝ) := by
        rw [le_div_iff₀ hlogz_pos, one_mul]; exact Real.log_le_log hz_pos hzD
      exact ((h_ex_univ z hz D).1 hzD).trans
        (mul_le_mul_of_nonneg_right (le_max_right K K') (riPhiUpper_sub_one_pos hs1).le)
    · intro hz2D
      have hs2 : 2 ≤ Real.log D / Real.log (z : ℝ) := by
        rw [le_div_iff₀ hlogz_pos]
        calc 2 * Real.log (z : ℝ) = Real.log ((z : ℝ) ^ 2) := by rw [Real.log_pow]; ring
          _ ≤ Real.log D := Real.log_le_log (by positivity) hz2D
      exact ((h_ex_univ z hz D).2 hz2D).trans
        (mul_le_mul_of_nonneg_right (le_max_right K K') (one_sub_riPhiLower_pos hs2).le)
  let M : ℝ := (3 * K₀ * Real.exp 4) * (3 * Real.exp (-3))
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have h_tend : Filter.Tendsto (fun n : ℕ ↦ (91 / 100 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h_ev : ∀ᶠ n : ℕ in Filter.atTop, (91 / 100 : ℝ) ^ n < (ε / 2) / M :=
    h_tend (Iio_mem_nhds (div_pos (div_pos hε zero_lt_two) hM_pos))
  obtain ⟨n, hn_all⟩ := Filter.eventually_atTop.mp h_ev
  have hn : (91 / 100 : ℝ) ^ n < (ε / 2) / M := hn_all n le_rfl
  have h_prod_le : (3 * K₀ * Real.exp 4) * (91 / 100 : ℝ) ^ n * (3 * Real.exp (-3)) ≤ ε / 2 := by
    have h1 : (91 / 100 : ℝ) ^ n * M ≤ ε / 2 := (lt_div_iff₀ hM_pos).mp hn |>.le
    calc (3 * K₀ * Real.exp 4) * (91 / 100 : ℝ) ^ n * (3 * Real.exp (-3))
        = (91 / 100 : ℝ) ^ n * M := by dsimp [M]; ring
      _ ≤ ε / 2 := h1
  obtain ⟨Z₀, hZ₀2, h_ind⟩ :=
    lemma5_induction hC₃_ge1 hK₀2 hC₃ h_univ₀ h_ex_univ₀ n (ε / 2) (by positivity)
  refine ⟨Z₀, hZ₀2, fun z hzZ₀ D ↦ ?_⟩
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hVz_pos := mertensProd_pos z
  constructor
  · intro hzD
    have hs1 : 1 ≤ Real.log D / Real.log (z : ℝ) := by
      rw [le_div_iff₀ hlogz_pos, one_mul]; exact Real.log_le_log hz_pos hzD
    have h1 := (h_ind z hzZ₀ D).1 hzD
    have hu := uPlus_le_three_exp_neg_three hs1
    have h_ex_le : excessPlus D z ≤ ε := by
      have h_mul := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (3 * K₀ * Real.exp 4) * (91 / 100 : ℝ) ^ n)
      linarith only [h1, h_mul, h_prod_le]
    have h_dp : deltaPlus D z ≤ (riPhiUpper (Real.log D / Real.log (z : ℝ)) - 1) + ε := by
      unfold excessPlus at h_ex_le; linarith only [h_ex_le]
    unfold deltaPlus at h_dp
    rw [div_le_iff₀ hVz_pos] at h_dp
    linarith only [h_dp]
  · intro hz2D
    have hs2 : 2 ≤ Real.log D / Real.log (z : ℝ) := by
      rw [le_div_iff₀ hlogz_pos]
      calc 2 * Real.log (z : ℝ) = Real.log ((z : ℝ) ^ 2) := by rw [Real.log_pow]; ring
        _ ≤ Real.log D := Real.log_le_log (by positivity) hz2D
    have h1 := (h_ind z hzZ₀ D).2 hz2D
    have hu := uMinus_le_three_exp_neg_three hs2
    have h_ex_le : excessMinus D z ≤ ε := by
      have h_mul := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (3 * K₀ * Real.exp 4) * (91 / 100 : ℝ) ^ n)
      linarith only [h1, h_mul, h_prod_le]
    have h_dm : deltaMinus D z ≤ (1 - riPhiLower (Real.log D / Real.log (z : ℝ))) + ε := by
      unfold excessMinus at h_ex_le; linarith only [h_ex_le]
    unfold deltaMinus at h_dm
    rw [div_le_iff₀ hVz_pos] at h_dm
    linarith only [h_dm]

end Andrica
