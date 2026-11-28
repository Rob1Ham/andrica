import Andrica.SmallLargeDivisorSieveSplit
import Andrica.LinearSieveBarriers

/-!
# Task `A2_04c3` — Asymptotic Rosser–Iwaniec Barrier Bounds for `[z₀, z)`-Rough Box-Majorized Main Terms

Isolated Neon proof task (`Andrica/Tasks/A2_04c3_BoxRoughMainTermAsymptotics.lean`).
Proves the linear-sieve main-term barrier bounds for `riBoxRoughMainUpper D E z₀ z` and
`riBoxRoughMainLower D E z₀ z` (`A2_04c2`) needed for Track A2 `P₂` (`A2_04`):

For every `ε > 0`, there exist `η₀ > 0`, `S₀ ≥ 20`, and `Z₀ ≥ 2` such that whenever `0 < η ≤ η₀`,
`Z₀ ≤ z₀ ≤ z`, `E` is a prime majorant satisfying `p ≤ E p ≤ p ^ (1 + η)` and `E p ≤ D` on
`[z₀, z)`, and `S₀ * Real.log z₀ ≤ Real.log D`:
- If `1 ≤ σ` (where `σ := Real.log D / ((1 + η) * Real.log z)`):
  `riBoxRoughMainUpper D E z₀ z ≤ V_rough * (riPhiUpper σ + ε)`.
- If `2 ≤ σ`:
  `V_rough * (riPhiLower σ - ε) ≤ riBoxRoughMainLower D E z₀ z`.

### Clean Self-Contained Proof Blueprint (Even Simpler Than `A2_01e2`: Base `z = z₀` Has `Δ± = 0`!)
Let `V_r(p) := ∏ q ∈ p.primesBelow \ z₀.primesBelow, (1 - 1 / (q : ℝ))`,
`Δ⁺(D, z) := (riBoxRoughMainUpper D E z₀ z - V_r(z)) / V_r(z) ≥ 0`, and
`Δ⁻(D, z) := (V_r(z) - riBoxRoughMainLower D E z₀ z) / V_r(z) ≥ 0` (`A2_04c2.1`).
Notice `V_r(p) / V_r(z) = V(p) / V(z)` (exact cancellation of `V(z₀)`!), AND at `z = z₀`,
`Δ⁺(D, z₀) = Δ⁻(D, z₀) = 0` identically (zero `z < Z_*` base case needed when `z₀ ≥ Z₀`!).
1. **Universal Mertens Ratio & One-Direction Abel Bound** (from `A2_01a.2` + `A2_01a.3`):
   For all `2 ≤ w ≤ z`, `(log z / log w)(1 - C₃ / log w) ≤ V(w)/V(z) ≤ (log z / log w)(1 + C₃ / log w)`.
   For continuous antitone `g : [σ, σ₀] → ℝ≥0`, summing by parts against `V(w)/V(z) - 1` bounds
   `∑_{z₁ ≤ p < z} (V(p) / (p V(z))) g(σ_p)` by `(1/σ) ∫_σ^{σ₀} g(t) dt + O(1 / log z₁)` (with
   `σ_p := Real.log D / ((1 + η) * Real.log p)` — notice `d(log p)/log p = d(σ_p)/σ_p` is
   invariant under rescaling `log p` by `1 + η`, so the Jacobian `1 / σ` is IDENTICAL!).
2. **Crucial `E`-Shift Property**:
   For every `p ∈ [z₀, z)`, `E p ≤ p ^ (1 + η)` gives `log(D / E p) ≥ log D - (1 + η) log p`, so
   `σ(D / E p, p) ≥ σ(D, p) - 1`! Since `riPhiUpper` is antitone and `riPhiLower` is monotone,
   replacing `σ(D / E p, p)` by `σ(D, p) - 1` goes in the **favorable** direction for BOTH `G⁺` and `G⁻`!
   And for the extra `(E p)^3 < D` strip where `σ(D, p) ≤ 3` (hence `p ∈ [D^{1/(3(1+η))}, D^{1/3})`),
   since `D / E p > (E p)^2 ≥ p^2`, `Δ⁻(D / E p, p)` is uniformly bounded (`≤ C_strip`), while
   `∑_{D^{1/(3(1+η))} ≤ p < D^{1/3}} V(p)/(p V(z)) = O(η)` — crushed by choosing `η₀` small!
3. **Step 1 (Universal Exponential Decay via Strong Induction on `z ≥ z₀`)**:
   Using the exact damping factor `W(z) := 2 - B / log z ∈ [1, 2)` (for `z ≥ z₀ ≥ exp(100 B)`),
   prove `Δ⁺(D, z) ≤ K₀ W(z) (riPhiUpper σ - 1)` (`1 ≤ σ`) and `Δ⁻(D, z) ≤ K₀ W(z) (1 - riPhiLower σ)`
   (`2 ≤ σ`, extended cleanly to `2 / (1 + η) ≤ σ` using `1 - riPhiLower 2 ≤ 2` on `[2/(1+η), 2)` for the
   tiny `O(η)` cutoff strip!). At `z = z₀`, `Δ± = 0` closes base case in 1 line!
4. **Step 2 (Finite Induction on `n = 0, 1, ..., N` with `ρ = 91/100`)**:
   Using `u⁺(s) = if s < 3 then (3 / s) * exp (-3) else exp (-s)` and `u⁻(s) = exp (-s)`, run
   finite induction on `n` cutting at `z₁ := max z₀ ⌊D ^ (1 / ((1 + η) * (S_* + 1)))⌋₊`, absorbing
   both the `O(η)` strip error and `O(1 / log z₀)` Mertens error into `δ`, and stopping when
   `A₀ * (91 / 100) ^ N * (3 * exp (-3)) ≤ ε / 2`!

Do NOT edit any other file. Keep the `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Finset Filter Topology MeasureTheory ArithmeticFunction

/-! ### Section 1: Mertens Product, Ratio Bounds & Generalized Abel Summation -/

private noncomputable def mertensProd (z : ℕ) : ℝ :=
  ∏ p ∈ z.primesBelow, (1 - 1 / (p : ℝ))

private noncomputable def mertensRough (z₀ z : ℕ) : ℝ :=
  ∏ p ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / (p : ℝ))

private lemma mertensProd_pos (z : ℕ) : 0 < mertensProd z := by
  unfold mertensProd
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
  have hle : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  linarith

private lemma mertensRough_pos (z₀ z : ℕ) : 0 < mertensRough z₀ z := by
  unfold mertensRough
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Nat.mem_primesBelow.mp (Finset.sdiff_subset hp)).2.two_le
  have hle : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  linarith

private lemma mertensRough_ratio_eq {z₀ p z : ℕ} (hp : z₀ ≤ p) (hpz : p ≤ z) :
    mertensRough z₀ p / mertensRough z₀ z = mertensProd p / mertensProd z := by
  have hsub1 : z₀.primesBelow ⊆ p.primesBelow := Nat.primesBelow_mono hp
  have hsub2 : z₀.primesBelow ⊆ z.primesBelow := Nat.primesBelow_mono (hp.trans hpz)
  unfold mertensRough mertensProd
  have h1 : (∏ q ∈ p.primesBelow \ z₀.primesBelow, (1 - 1 / (q : ℝ))) *
      (∏ q ∈ z₀.primesBelow, (1 - 1 / (q : ℝ))) =
      ∏ q ∈ p.primesBelow, (1 - 1 / (q : ℝ)) := Finset.prod_sdiff hsub1
  have h2 : (∏ q ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / (q : ℝ))) *
      (∏ q ∈ z₀.primesBelow, (1 - 1 / (q : ℝ))) =
      ∏ q ∈ z.primesBelow, (1 - 1 / (q : ℝ)) := Finset.prod_sdiff hsub2
  have hVz₀ : 0 < ∏ q ∈ z₀.primesBelow, (1 - 1 / (q : ℝ)) := mertensProd_pos z₀
  have hVz : 0 < ∏ q ∈ z.primesBelow, (1 - 1 / (q : ℝ)) := mertensProd_pos z
  have hVr : 0 < ∏ q ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / (q : ℝ)) := mertensRough_pos z₀ z
  rw [← h1, ← h2]
  field_simp [hVz₀.ne', hVr.ne']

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
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hz
  induction d with
  | zero => simp
  | succ d ih =>
    have hd : z₀ ≤ z₀ + d := Nat.le_add_right z₀ d
    have ih' := ih hd
    rw [← add_assoc]
    set w := z₀ + d
    have hw_sub1 : z₀.primesBelow ⊆ w.primesBelow := Nat.primesBelow_mono hd
    have hw_sub2 : z₀.primesBelow ⊆ (w + 1).primesBelow :=
      Nat.primesBelow_mono (Nat.le_add_right z₀ (d + 1))
    by_cases hwp : w.Prime
    · have hsdiff : (w + 1).primesBelow \ z₀.primesBelow =
          insert w (w.primesBelow \ z₀.primesBelow) := by
        rw [primesBelow_succ_eq]
        simp only [hwp, ↓reduceIte]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hq, hnq⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hq, hnq⟩
        · rintro (rfl | ⟨hq, hnq⟩)
          · refine ⟨Or.inl rfl, fun h ↦ ?_⟩
            have := (Nat.mem_primesBelow.mp h).1
            omega
          · exact ⟨Or.inr hq, hnq⟩
      have hw_not : w ∉ w.primesBelow \ z₀.primesBelow := by
        simp [Finset.mem_sdiff, Nat.mem_primesBelow]
      have hprod_step : mertensProd (w + 1) = (1 - 1 / (w : ℝ)) * mertensProd w := by
        unfold mertensProd
        rw [primesBelow_succ_eq]
        simp only [hwp, ↓reduceIte]
        rw [Finset.prod_insert (by simp [Nat.mem_primesBelow])]
      rw [hsdiff, Finset.sum_insert hw_not, hprod_step, ih']
      ring
    · have hsdiff : (w + 1).primesBelow \ z₀.primesBelow = w.primesBelow \ z₀.primesBelow := by
        rw [primesBelow_succ_eq]
        simp only [hwp, ↓reduceIte]
      have hprod_step : mertensProd (w + 1) = mertensProd w := by
        unfold mertensProd
        rw [primesBelow_succ_eq]
        simp only [hwp, ↓reduceIte]
      rw [hsdiff, hprod_step, ih']

private lemma sum_mertens_sdiff_eq {z₁ z₂ : ℕ} (hz : z₁ ≤ z₂) :
    ∑ p ∈ z₂.primesBelow \ z₁.primesBelow,
        mertensProd p / ((p : ℝ) * mertensProd z₂) =
      mertensProd z₁ / mertensProd z₂ - 1 := by
  have htel := mertensProd_telescoping hz
  have hVz₂ : 0 < mertensProd z₂ := mertensProd_pos z₂
  have h_sum :
      (∑ p ∈ z₂.primesBelow \ z₁.primesBelow, mertensProd p / ((p : ℝ) * mertensProd z₂)) =
        (∑ p ∈ z₂.primesBelow \ z₁.primesBelow, (1 / (p : ℝ)) * mertensProd p) / mertensProd z₂ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [h_sum]
  have heq : ∑ p ∈ z₂.primesBelow \ z₁.primesBelow, (1 / (p : ℝ)) * mertensProd p =
      mertensProd z₁ - mertensProd z₂ := by linarith
  rw [heq]
  field_simp [hVz₂.ne']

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
    {z₀ z : ℕ} (hz₀ : 2 ≤ z₀) (hz : z₀ ≤ z) {L : ℝ} (hL : 0 < L)
    {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc (L / Real.log (z : ℝ)) (L / Real.log (z₀ : ℝ))))
    (hg_anti : AntitoneOn g (Set.Icc (L / Real.log (z : ℝ)) (L / Real.log (z₀ : ℝ))))
    (hg_nn : ∀ t ∈ Set.Icc (L / Real.log (z : ℝ)) (L / Real.log (z₀ : ℝ)), 0 ≤ g t) :
    ∑ p ∈ z.primesBelow \ z₀.primesBelow,
        (mertensProd p / ((p : ℝ) * mertensProd z)) * g (L / Real.log (p : ℝ)) ≤
      (1 / (L / Real.log (z : ℝ))) *
          (∫ t in (L / Real.log (z : ℝ))..(L / Real.log (z₀ : ℝ)), g t) +
        (C₃ / Real.log (z : ℝ)) * g (L / Real.log (z : ℝ)) +
        (2 * C₃ / ((L / Real.log (z : ℝ)) * L)) *
          (∫ t in (L / Real.log (z : ℝ))..(L / Real.log (z₀ : ℝ)), t * g t) := by
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  set s : ℝ := L / Real.log (z : ℝ)
  set s₀ : ℝ := L / Real.log (z₀ : ℝ)
  have hs_pos : 0 < s := div_pos hL hlogz_pos
  have hs_le_s₀ : s ≤ s₀ :=
    div_le_div_of_nonneg_left hL.le hlogz₀_pos (Real.log_le_log hz₀_pos (by exact_mod_cast hz))
  have hs_mem : s ∈ Set.Icc s s₀ := ⟨le_rfl, hs_le_s₀⟩
  rcases eq_or_lt_of_le hz with rfl | hz_lt
  · simp only [s, s₀, Finset.sdiff_self, Finset.sum_empty, intervalIntegral.integral_same,
      mul_zero, zero_add, add_zero]
    exact mul_nonneg (div_nonneg hC₃_nn hlogz_pos.le) (hg_nn s hs_mem)
  have hz₀z_real : (z₀ : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  let h : ℝ → ℝ := fun x ↦ g (L / Real.log x)
  have h_mem : ∀ x ∈ Set.Icc (z₀ : ℝ) (z : ℝ), L / Real.log x ∈ Set.Icc s s₀ := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hz₀_pos hx.1
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlogz₀_pos (Real.log_le_log hz₀_pos hx.1)
    exact ⟨div_le_div_of_nonneg_left hL.le hlogx_pos (Real.log_le_log hx_pos hx.2),
      div_le_div_of_nonneg_left hL.le hlogz₀_pos (Real.log_le_log hz₀_pos hx.1)⟩
  have h_mono : MonotoneOn h (Set.Icc (z₀ : ℝ) (z : ℝ)) := by
    intro x₁ hx₁ x₂ hx₂ hx12
    have hlog1 : 0 < Real.log x₁ := lt_of_lt_of_le hlogz₀_pos (Real.log_le_log hz₀_pos hx₁.1)
    have hlog_le : Real.log x₁ ≤ Real.log x₂ :=
      Real.log_le_log (lt_of_lt_of_le hz₀_pos hx₁.1) hx12
    exact hg_anti (h_mem x₂ hx₂) (h_mem x₁ hx₁)
      (div_le_div_of_nonneg_left hL.le hlog1 hlog_le)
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
          (mertensProd p / ((p : ℝ) * mertensProd z)) * g (L / Real.log (p : ℝ)) =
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
          (2 * C₃ / (s * L)) * (∫ t in s..s₀, t * g t) := by
    let φ : ℝ → ℝ := fun x ↦ L / Real.log x
    let φ' : ℝ → ℝ := fun x ↦ -(L / (x * (Real.log x) ^ 2))
    let G : ℝ → ℝ := fun t ↦ (1 / s) * g t + (2 * C₃ / (s * L)) * (t * g t)
    have hφ_deriv : ∀ x ∈ Set.uIcc (z₀ : ℝ) (z : ℝ), HasDerivAt φ (φ' x) x := by
      intro x hx
      rw [Set.uIcc_of_le hz₀z_real] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hz₀_pos hx.1
      have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlogz₀_pos (Real.log_le_log hz₀_pos hx.1)
      have hd := ((Real.hasDerivAt_log hx_pos.ne').inv hlogx_pos.ne').const_mul L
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
      field_simp [hL.ne', hlogz_pos.ne', hlogx_pos.ne', hx_pos.ne']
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

/-! ### Section 2: Contracting Eigenfunction `(u⁺, u⁻)` (`ρ = 91/100`) & Moment Bounds -/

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

private lemma uPlus_ge_exp_neg_three {s : ℝ} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    Real.exp (-3) ≤ uPlus s := by
  unfold uPlus
  split_ifs with hlt
  · have h1 : 1 ≤ 3 / s := (one_le_div (by linarith)).mpr hs3
    simpa using mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-3 : ℝ)).le
  · have : s = 3 := le_antisymm hs3 (not_lt.mp hlt)
    rw [this]

private lemma uMinus_contract {s b : ℝ} (hs : 3 ≤ s) (_hsb : s ≤ b) :
    (1 / s) * ∫ t in s..b, uMinus (t - 1) ≤ (91 / 100 : ℝ) * uPlus s := by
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

private lemma uMinus_moment_le {s b : ℝ} (hs : 3 ≤ s) (hsb : s ≤ b) :
    ∫ t in s..b, t * uMinus (t - 1) ≤ 10 * s * uPlus s := by
  have hs_pos : 0 < s := by linarith
  have h_uplus : uPlus s = Real.exp (-s) := by
    unfold uPlus; simp only [not_lt.mpr hs, ↓reduceIte]
  have hd : ∀ t ∈ Set.uIcc s b,
      HasDerivAt (fun x : ℝ ↦ -(x + 1) * Real.exp (-(x - 1))) (t * uMinus (t - 1)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x + 1)) (-1) t := by
      simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).fun_neg
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x - 1))) (-Real.exp (-(t - 1))) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ -(x - 1)) (-1) t := by
        simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).fun_neg
      refine hlin.exp.congr_deriv ?_; ring
    refine (h1.mul h2).congr_deriv ?_
    unfold uMinus
    ring
  have hcont : Continuous (fun t : ℝ ↦ t * uMinus (t - 1)) :=
    continuous_id.mul (uMinus_cont.comp (continuous_id.sub continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  have hb_nn : 0 ≤ (b + 1) * Real.exp (-(b - 1)) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  have hexp1 : Real.exp (-(s - 1)) = Real.exp 1 * Real.exp (-s) := by
    rw [← Real.exp_add]; congr 1; ring
  have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hs1_le : s + 1 ≤ 2 * s := by linarith
  rw [h_uplus]
  calc -(b + 1) * Real.exp (-(b - 1)) - -(s + 1) * Real.exp (-(s - 1))
      = (s + 1) * (Real.exp 1 * Real.exp (-s)) - (b + 1) * Real.exp (-(b - 1)) := by
          rw [hexp1]; ring
    _ ≤ (s + 1) * (Real.exp 1 * Real.exp (-s)) := by linarith
    _ ≤ (2 * s) * (3 * Real.exp (-s)) := by
          gcongr
    _ ≤ 10 * s * Real.exp (-s) := by
          nlinarith [(Real.exp_pos (-s)).le]

private lemma uPlus_moment_le {s b : ℝ} (hs : 2 ≤ s) (hsb : s ≤ b) :
    ∫ t in s..b, t * uPlus (t - 1) ≤ 30 * s * uMinus s := by
  have hu_int : IntervalIntegrable (fun t : ℝ ↦ t * uPlus (t - 1)) volume s b := by
    have h_comp : ContinuousOn (fun t : ℝ ↦ t * uPlus (t - 1)) (Set.Icc s b) :=
      continuousOn_id.mul (uPlus_cont.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ show (1 : ℝ) ≤ t - 1 by linarith [ht.1, hs])
    exact h_comp.intervalIntegrable_of_Icc hsb
  have hexp_tail : ∀ a c : ℝ, 4 ≤ a → a ≤ c →
      ∫ t in a..c, t * uPlus (t - 1) ≤ (a + 1) * Real.exp 1 * Real.exp (-a) := by
    intro a c ha hac
    have h_eq : ∫ t in a..c, t * uPlus (t - 1) = ∫ t in a..c, t * Real.exp (-(t - 1)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hac] at ht
      have ht3 : 3 ≤ t - 1 := by linarith [ht.1, ha]
      unfold uPlus; simp only [not_lt.mpr ht3, ↓reduceIte]
    have hd : ∀ t ∈ Set.uIcc a c,
        HasDerivAt (fun x : ℝ ↦ -(x + 1) * Real.exp (-(x - 1))) (t * Real.exp (-(t - 1))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ -(x + 1)) (-1) t := by
        simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).fun_neg
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x - 1))) (-Real.exp (-(t - 1))) t := by
        have hlin : HasDerivAt (fun x : ℝ ↦ -(x - 1)) (-1) t := by
          simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).fun_neg
        refine hlin.exp.congr_deriv ?_; ring
      refine (h1.mul h2).congr_deriv ?_; ring
    have hcont : Continuous (fun t : ℝ ↦ t * Real.exp (-(t - 1))) :=
      continuous_id.mul (Real.continuous_exp.comp (continuous_neg.comp (continuous_id.sub continuous_const)))
    rw [h_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    have hc_nn : 0 ≤ (c + 1) * Real.exp (-(c - 1)) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    have hexp1 : Real.exp (-(a - 1)) = Real.exp 1 * Real.exp (-a) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp1] at *
    linarith
  have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  by_cases hs4 : 4 ≤ s
  · have h1 := hexp_tail s b hs4 hsb
    unfold uMinus
    calc ∫ t in s..b, t * uPlus (t - 1)
        ≤ (s + 1) * Real.exp 1 * Real.exp (-s) := h1
      _ ≤ (2 * s) * 3 * Real.exp (-s) := by gcongr; linarith
      _ ≤ 30 * s * Real.exp (-s) := by nlinarith [(Real.exp_pos (-s)).le]
  · have hs_le4 : s ≤ 4 := le_of_not_ge hs4
    set m := min b 4
    have hsm : s ≤ m := le_min hsb hs_le4
    have hmb : m ≤ b := min_le_left b 4
    have hm4 : m ≤ 4 := min_le_right b 4
    have hu_int1 : IntervalIntegrable (fun t : ℝ ↦ t * uPlus (t - 1)) volume s m :=
      hu_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le hsb]; exact ⟨hsm, hmb⟩))
    have hu_int2 : IntervalIntegrable (fun t : ℝ ↦ t * uPlus (t - 1)) volume m b :=
      hu_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hsb]; exact ⟨hsm, hmb⟩) Set.right_mem_uIcc)
    have h_split := intervalIntegral.integral_add_adjacent_intervals hu_int1 hu_int2
    have h_part1 : ∫ t in s..m, t * uPlus (t - 1) ≤ 4 * 3 * Real.exp (-3) * Real.log 3 := by
      have h_le4 : ∫ t in s..m, t * uPlus (t - 1) ≤ ∫ t in s..m, 4 * uPlus (t - 1) := by
        refine intervalIntegral.integral_mono_on hsm hu_int1 ?_ fun t ht ↦ ?_
        · have h_comp : ContinuousOn (fun t : ℝ ↦ 4 * uPlus (t - 1)) (Set.Icc s m) :=
            continuousOn_const.mul (uPlus_cont.comp (continuous_id.sub continuous_const).continuousOn
              fun t ht' ↦ show (1 : ℝ) ≤ t - 1 by linarith [ht'.1, hs])
          exact h_comp.intervalIntegrable_of_Icc hsm
        · have hu_nn : 0 ≤ uPlus (t - 1) := (uPlus_pos (by linarith [ht.1, hs])).le
          exact mul_le_mul_of_nonneg_right (ht.2.trans hm4) hu_nn
      have h_eq1 : ∫ t in s..m, uPlus (t - 1) =
          ∫ t in s..m, (3 * Real.exp (-3)) / (t - 1) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hsm] at ht
        rcases eq_or_lt_of_le (ht.2.trans hm4) with h4 | hlt4
        · unfold uPlus
          rw [show t - 1 = 3 by linarith]
          simp only [lt_self_iff_false, ↓reduceIte]
          ring
        · unfold uPlus; simp only [show t - 1 < 3 by linarith, ↓reduceIte]; ring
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
      have h_int_m : ∫ t in s..m, uPlus (t - 1) =
          3 * Real.exp (-3) * (Real.log (m - 1) - Real.log (s - 1)) := by
        rw [h_eq1, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc hsm)]
        ring
      have hlog_le : Real.log (m - 1) - Real.log (s - 1) ≤ Real.log 3 := by
        have hm1_pos : 0 < m - 1 := by linarith
        have hs1_pos : 0 < s - 1 := by linarith
        rw [← Real.log_div hm1_pos.ne' hs1_pos.ne']
        exact Real.log_le_log (div_pos hm1_pos hs1_pos) ((div_le_iff₀ hs1_pos).mpr (by nlinarith))
      rw [intervalIntegral.integral_const_mul, h_int_m] at h_le4
      have hmul : 4 * (3 * Real.exp (-3) * (Real.log (m - 1) - Real.log (s - 1))) ≤
          4 * 3 * Real.exp (-3) * Real.log 3 := by
        have : 0 ≤ 4 * (3 * Real.exp (-3)) := by positivity
        nlinarith
      exact h_le4.trans hmul
    have h_part2 : ∫ t in m..b, t * uPlus (t - 1) ≤ 5 * Real.exp (-3) := by
      rcases le_or_gt b 4 with hb4 | hb4
      · have hm_eq : m = b := min_eq_left hb4
        rw [hm_eq, intervalIntegral.integral_same]
        positivity
      · have hm_eq : m = 4 := min_eq_right hb4.le
        rw [hm_eq]
        have htail := hexp_tail 4 b le_rfl hb4.le
        have hexp : Real.exp 1 * Real.exp (-4) = Real.exp (-3) := by
          rw [← Real.exp_add]; norm_num
        linarith
    have hlog3 : Real.log 3 ≤ 11 / 10 := by linarith [Real.log_three_lt_d9]
    have h_total : ∫ t in s..b, t * uPlus (t - 1) ≤ 19 * Real.exp (-3) := by
      have hexp3_nn : 0 ≤ Real.exp (-3) := (Real.exp_pos (-3)).le
      have h1 : 4 * 3 * Real.exp (-3) * Real.log 3 ≤ 4 * 3 * Real.exp (-3) * (11 / 10) := by
        gcongr
      nlinarith
    have hexp_cmp : Real.exp (-3) ≤ 3 * Real.exp (-s) := by
      have h1 : Real.exp (-4) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-3) = Real.exp 1 * Real.exp (-4) := by
        rw [← Real.exp_add]; norm_num
      nlinarith [(Real.exp_pos (-4)).le]
    unfold uMinus
    nlinarith [(Real.exp_pos (-s)).le, (Real.exp_pos (-3)).le]

/-! ### Section 3: Buchstab Identities, Extra-Strip Bound & Step 1 Universal Bound -/

private noncomputable def σBox (D η : ℝ) (z : ℕ) : ℝ :=
  Real.log D / ((1 + η) * Real.log (z : ℝ))

private noncomputable def deltaPlus (D η : ℝ) (E : ℕ → ℝ) (z₀ z : ℕ) : ℝ :=
  riBoxRoughMainUpper D E z₀ z / mertensRough z₀ z - riPhiUpper (σBox D η z)

private noncomputable def deltaMinus (D η : ℝ) (E : ℕ → ℝ) (z₀ z : ℕ) : ℝ :=
  riPhiLower (σBox D η z) - riBoxRoughMainLower D E z₀ z / mertensRough z₀ z

private lemma σBox_pos {D η : ℝ} (hD : 1 < D) (hη : 0 < η) {z : ℕ} (hz : 2 ≤ z) :
    0 < σBox D η z := by
  unfold σBox
  exact div_pos (Real.log_pos hD)
    (mul_pos (by linarith) (Real.log_pos (by exact_mod_cast (by omega : 1 < z))))

private lemma σBox_antitone_z {D η : ℝ} (hD : 1 ≤ D) (hη : 0 ≤ η) {z₁ z₂ : ℕ}
    (hz₁ : 2 ≤ z₁) (hz : z₁ ≤ z₂) :
    σBox D η z₂ ≤ σBox D η z₁ := by
  unfold σBox
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  have hlog1 : 0 < Real.log (z₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₁))
  have hz1_pos : (0 : ℝ) < (z₁ : ℝ) := by exact_mod_cast (by omega : 0 < z₁)
  exact div_le_div_of_nonneg_left hlogD (mul_pos (by linarith) hlog1)
    (mul_le_mul_of_nonneg_left (Real.log_le_log hz1_pos (by exact_mod_cast hz)) (by linarith))

private lemma σBox_step_ge {D η : ℝ} (hD : 0 < D) (hη : 0 < η) {E : ℕ → ℝ} {p : ℕ}
    (hp2 : 2 ≤ p) (hEp_pos : 0 < E p) (hEp_le : E p ≤ (p : ℝ) ^ (1 + η)) :
    (Real.log D / ((1 + η) * Real.log (p : ℝ))) - 1 ≤ σBox (D / E p) η p := by
  unfold σBox
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have h1η_pos : 0 < 1 + η := by linarith
  have hden_pos : 0 < (1 + η) * Real.log (p : ℝ) := mul_pos h1η_pos hlogp_pos
  have hlog_E : Real.log (E p) ≤ (1 + η) * Real.log (p : ℝ) := by
    calc Real.log (E p) ≤ Real.log ((p : ℝ) ^ (1 + η)) := Real.log_le_log hEp_pos hEp_le
      _ = (1 + η) * Real.log (p : ℝ) := Real.log_rpow hp_pos (1 + η)
  rw [Real.log_div hD.ne' hEp_pos.ne']
  rw [le_div_iff₀ hden_pos, sub_mul, div_mul_cancel₀ _ hden_pos.ne', one_mul]
  linarith

private lemma σBox_step_le_of_ge {D η : ℝ} (hD : 0 < D) (hη : 0 < η) {E : ℕ → ℝ} {p : ℕ}
    (hp2 : 2 ≤ p) (hEp_ge : (p : ℝ) ≤ E p) :
    σBox (D / E p) η p ≤ Real.log D / ((1 + η) * Real.log (p : ℝ)) := by
  unfold σBox
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hEp_pos : 0 < E p := lt_of_lt_of_le hp_pos hEp_ge
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hden_pos : 0 < (1 + η) * Real.log (p : ℝ) := mul_pos (by linarith) hlogp_pos
  have hlog_E : 0 ≤ Real.log (E p) :=
    Real.log_nonneg (le_trans (by exact_mod_cast (by omega : 1 ≤ p)) hEp_ge)
  rw [Real.log_div hD.ne' hEp_pos.ne']
  exact div_le_div_of_nonneg_right (by linarith) hden_pos.le

private lemma exp_neg_three_ge : (1 / 21 : ℝ) ≤ Real.exp (-3) := by
  have he : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have he3_eq : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h1_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h3_le21 : Real.exp 3 ≤ 21 := by
    rw [he3_eq]; nlinarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos 3) h3_le21

private lemma exp_four_le_80 : Real.exp 4 ≤ 80 := by
  have he1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have he2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have he4_eq : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have h1_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2_le : Real.exp 2 ≤ (272 / 100) * (272 / 100) := by rw [he2_eq]; nlinarith
  have h2_nn : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
  rw [he4_eq]; nlinarith

private lemma riPhiUpper_le_four {s : ℝ} (hs : 1 ≤ s) : riPhiUpper s ≤ 4 := by
  obtain ⟨_, hU_anti, _, _, _, _⟩ := riPhi_continuous_mono_and_range
  have h1 : riPhiUpper s ≤ riPhiUpper 1 := hU_anti (by simp) hs hs
  have hPhi1 : riPhiUpper 1 = riM := by
    unfold riPhiUpper
    simp
  obtain ⟨_, hM_hi, _⟩ := riM_and_riDeltaL_bounds
  linarith

private lemma riPhiLower_ge_neg_one_tenth {s : ℝ} (hs : 2 ≤ s) : -(1 / 10 : ℝ) ≤ riPhiLower s := by
  obtain ⟨_, _, _, _, hL_mono, _⟩ := riPhi_continuous_mono_and_range
  have h1 : riPhiLower 2 ≤ riPhiLower s := hL_mono (by simp) hs hs
  have hPhi2 : riPhiLower 2 = -riDeltaL / 2 := by
    unfold riPhiLower
    simp only [show (2 : ℝ) ≤ 4 by norm_num, ↓reduceIte, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.log_one, mul_zero, zero_sub]
  obtain ⟨_, _, _, hdL_hi, _⟩ := riM_and_riDeltaL_bounds
  linarith

private lemma riPhiUpper_tail_exp23 {s : ℝ} (hs : 4 < s) :
    riPhiUpper s - 1 = (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 4)) := by
  unfold riPhiUpper
  have h3 : ¬ s ≤ 3 := by linarith
  have h4 : ¬ s ≤ 4 := by linarith
  simp [h3, h4]

private lemma riPhiLower_tail_exp23 {s : ℝ} (hs : 4 ≤ s) :
    1 - riPhiLower s = (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 4)) := by
  unfold riPhiLower
  rcases eq_or_lt_of_le hs with rfl | hgt
  · simp only [le_refl, ↓reduceIte, sub_self, mul_zero, Real.exp_zero, mul_one]
    have h4 : (4 : ℝ) - 1 = 3 := by norm_num
    rw [h4]
    unfold riDeltaL
    ring
  · have h4 : ¬ s ≤ 4 := not_le.mpr hgt
    simp [h4]

private lemma riPhiUpper_tail_le {s : ℝ} (hs : 4 < s) :
    riPhiUpper s - 1 ≤ 2 * Real.exp (-s) := by
  rw [riPhiUpper_tail_exp23 hs]
  have he4 := exp_four_le_80
  have hexp_cmp : Real.exp (-(23 / 10 : ℝ) * (s - 4)) ≤ Real.exp (-(s - 4)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexp_split : Real.exp (-(s - 4)) = Real.exp 4 * Real.exp (-s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split] at hexp_cmp
  have : (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 4)) ≤ (1 / 40 : ℝ) * (Real.exp 4 * Real.exp (-s)) :=
    mul_le_mul_of_nonneg_left hexp_cmp (by norm_num)
  nlinarith [(Real.exp_pos (-s)).le]

private lemma riPhiLower_tail_le {s : ℝ} (hs : 4 ≤ s) :
    1 - riPhiLower s ≤ 2 * Real.exp (-s) := by
  rw [riPhiLower_tail_exp23 hs]
  have he4 := exp_four_le_80
  have hexp_cmp : Real.exp (-(23 / 10 : ℝ) * (s - 4)) ≤ Real.exp (-(s - 4)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexp_split : Real.exp (-(s - 4)) = Real.exp 4 * Real.exp (-s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split] at hexp_cmp
  have : (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 4)) ≤ (1 / 40 : ℝ) * (Real.exp 4 * Real.exp (-s)) :=
    mul_le_mul_of_nonneg_left hexp_cmp (by norm_num)
  nlinarith [(Real.exp_pos (-s)).le]

private lemma sum_mertensRough_sdiff_eq {z₀ z₁ z₂ : ℕ} (hz₀ : z₀ ≤ z₁) (hz : z₁ ≤ z₂) :
    ∑ p ∈ z₂.primesBelow \ z₁.primesBelow,
        mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z₂) =
      mertensRough z₀ z₁ / mertensRough z₀ z₂ - 1 := by
  have htel := sum_mertens_sdiff_eq hz
  rw [mertensRough_ratio_eq hz₀ hz, ← htel]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hz₁p : z₁ ≤ p := by
    rw [Finset.mem_sdiff, Nat.mem_primesBelow] at hp
    by_contra hlt
    exact hp.2 (Nat.mem_primesBelow.mpr ⟨not_le.mp hlt, hp.1.2⟩)
  have hpz₂ : p < z₂ := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).1
  have hrp := mertensRough_ratio_eq (hz₀.trans hz₁p) hpz₂.le
  calc mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z₂)
      = (mertensRough z₀ p / mertensRough z₀ z₂) / (p : ℝ) := by ring
    _ = (mertensProd p / mertensProd z₂) / (p : ℝ) := by rw [hrp]
    _ = mertensProd p / ((p : ℝ) * mertensProd z₂) := by ring

private lemma sum_mertensRough_sdiff_div_eq {z₀ z₁ z₂ : ℕ} (hz₀ : z₀ ≤ z₁) (hz : z₁ ≤ z₂) :
    ∑ p ∈ z₂.primesBelow \ z₁.primesBelow,
        mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z₁) =
      1 - mertensRough z₀ z₂ / mertensRough z₀ z₁ := by
  have h := sum_mertensRough_sdiff_eq hz₀ hz
  have hV1 := (mertensRough_pos z₀ z₁).ne'
  have hV2 := (mertensRough_pos z₀ z₂).ne'
  have hmul := congrArg (fun x : ℝ ↦ (mertensRough z₀ z₂ / mertensRough z₀ z₁) * x) h
  rw [Finset.mul_sum] at hmul
  have hlhs : ∑ p ∈ z₂.primesBelow \ z₁.primesBelow,
        mertensRough z₀ z₂ / mertensRough z₀ z₁ *
          (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z₂)) =
      ∑ p ∈ z₂.primesBelow \ z₁.primesBelow,
        mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z₁) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    field_simp [hV1, hV2]
  rw [hlhs] at hmul
  rw [hmul]
  field_simp [hV1, hV2]

private lemma sigma_mertensRatio_diff
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_nn : 0 ≤ C₃) {z₀ z' z : ℕ} (hz₀ : 2 ≤ z₀) (hz' : z₀ ≤ z') (hz : z' ≤ z)
    {L : ℝ} (hL : 0 < L) (hsmall : C₃ / Real.log (z' : ℝ) ≤ 1 / 2) :
    let σ := L / Real.log (z : ℝ)
    let σ' := L / Real.log (z' : ℝ)
    let q := mertensRough z₀ z / mertensRough z₀ z'
    σ * (1 - C₃ / Real.log (z' : ℝ)) ≤ σ' * q ∧
    σ' * q ≤ σ * (1 + 2 * C₃ / Real.log (z' : ℝ)) ∧
    |σ' * q - σ| ≤ (2 * C₃ / Real.log (z' : ℝ)) * σ := by
  intro σ σ' q
  have hz'2 : 2 ≤ z' := hz₀.trans hz'
  have hlogz' : 0 < Real.log (z' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z'))
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hq_inv : 1 / q = mertensProd z' / mertensProd z := by
    dsimp [q]
    rw [one_div_div, mertensRough_ratio_eq hz' hz]
  have hq_pos : 0 < q := div_pos (mertensRough_pos z₀ z) (mertensRough_pos z₀ z')
  obtain ⟨hlo, hhi⟩ := hC₃ z' z hz'2 hz
  rw [← hq_inv] at hlo hhi
  have hσ_eq : Real.log (z : ℝ) / Real.log (z' : ℝ) = σ' / σ := by
    dsimp [σ, σ']
    field_simp [hL.ne', hlogz'.ne', hlogz.ne']
  rw [hσ_eq] at hlo hhi
  have hσ_pos : 0 < σ := div_pos hL hlogz
  have hσ'_pos : 0 < σ' := div_pos hL hlogz'
  set c := C₃ / Real.log (z' : ℝ)
  have hc_nn : 0 ≤ c := div_nonneg hC₃_nn hlogz'.le
  have h1mc_pos : 0 < 1 - c := by linarith
  have h1pc_pos : 0 < 1 + c := by linarith
  have hlow : σ * (1 - c) ≤ σ' * q := by
    have hmul := mul_le_mul_of_nonneg_right hhi hq_pos.le
    rw [one_div_mul_cancel hq_pos.ne'] at hmul
    have h1 : σ ≤ σ' * q * (1 + c) := by
      calc σ = σ * 1 := (mul_one σ).symm
        _ ≤ σ * ((σ' / σ) * (1 + c) * q) :=
          mul_le_mul_of_nonneg_left hmul hσ_pos.le
        _ = σ' * q * (1 + c) := by field_simp [hσ_pos.ne']
    have h2 : (1 - c) * (1 + c) ≤ 1 := by nlinarith
    calc σ * (1 - c)
        ≤ σ' * q * (1 + c) * (1 - c) := mul_le_mul_of_nonneg_right h1 h1mc_pos.le
      _ = σ' * q * ((1 - c) * (1 + c)) := by ring
      _ ≤ σ' * q * 1 := mul_le_mul_of_nonneg_left h2 (mul_pos hσ'_pos hq_pos).le
      _ = σ' * q := mul_one _
  have hupp : σ' * q ≤ σ * (1 + 2 * c) := by
    have hmul := mul_le_mul_of_nonneg_right hlo hq_pos.le
    rw [one_div_mul_cancel hq_pos.ne'] at hmul
    have h1 : σ' * q * (1 - c) ≤ σ := by
      calc σ' * q * (1 - c) = σ * ((σ' / σ) * (1 - c) * q) := by field_simp [hσ_pos.ne']
        _ ≤ σ * 1 := mul_le_mul_of_nonneg_left hmul hσ_pos.le
        _ = σ := mul_one _
    have h2 : σ' * q ≤ σ / (1 - c) := (le_div_iff₀ h1mc_pos).mpr h1
    have h3 : 1 / (1 - c) ≤ 1 + 2 * c := by
      rw [div_le_iff₀ h1mc_pos]
      have : 0 ≤ c * (1 - 2 * c) := mul_nonneg hc_nn (by linarith)
      linarith
    calc σ' * q ≤ σ * (1 / (1 - c)) := by rw [mul_one_div]; exact h2
      _ ≤ σ * (1 + 2 * c) := mul_le_mul_of_nonneg_left h3 hσ_pos.le
  have h2c_eq : 2 * C₃ / Real.log (z' : ℝ) = 2 * c := by dsimp [c]; ring
  rw [h2c_eq]
  refine ⟨hlow, hupp, ?_⟩
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (show 1 - 2 * c ≤ 1 - c by linarith) hσ_pos.le]
  · nlinarith

private lemma abel_mertensRough_cut_upper
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_nn : 0 ≤ C₃) {z₀ z' z : ℕ} (hz₀ : 2 ≤ z₀) (hz' : z₀ ≤ z') (hz : z' ≤ z)
    {L : ℝ} (hL : 0 < L) (hsmall : C₃ / Real.log (z' : ℝ) ≤ 1 / 2)
    {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc (L / Real.log (z : ℝ)) (L / Real.log (z' : ℝ))))
    (hg_anti : AntitoneOn g (Set.Icc (L / Real.log (z : ℝ)) (L / Real.log (z' : ℝ))))
    (hg_nn : ∀ t ∈ Set.Icc (L / Real.log (z : ℝ)) (L / Real.log (z' : ℝ)), 0 ≤ g t) :
    let σ := L / Real.log (z : ℝ)
    let σ' := L / Real.log (z' : ℝ)
    σ' * ∑ p ∈ z.primesBelow \ z'.primesBelow,
        (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) * g (L / Real.log (p : ℝ)) ≤
      (1 + 2 * C₃ / Real.log (z' : ℝ)) * (∫ t in σ..σ', g t) +
        ((2 * C₃ / Real.log (z' : ℝ)) * σ) * g σ +
        (4 * C₃ / L) * (∫ t in σ..σ', t * g t) := by
  intro σ σ'
  have hz'2 : 2 ≤ z' := hz₀.trans hz'
  have hC₃_hi : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)) :=
    fun w z hw hwz ↦ (hC₃ w z hw hwz).2
  have h_abel := abel_sdiff_antitone_upper hC₃_hi hC₃_nn hz'2 hz hL hg_cont hg_anti hg_nn
  set q := mertensRough z₀ z / mertensRough z₀ z'
  have hq_nn : 0 ≤ q := (div_pos (mertensRough_pos z₀ z) (mertensRough_pos z₀ z')).le
  have hσ'_nn : 0 ≤ σ' := (div_pos hL (Real.log_pos (by exact_mod_cast (by omega : 1 < z')))).le
  have h_lhs_eq :
      σ' * ∑ p ∈ z.primesBelow \ z'.primesBelow,
          (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) * g (L / Real.log (p : ℝ)) =
        (σ' * q) * ∑ p ∈ z.primesBelow \ z'.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * g (L / Real.log (p : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hz'p : z' ≤ p := by
      rw [Finset.mem_sdiff, Nat.mem_primesBelow] at hp
      by_contra hlt
      exact hp.2 (Nat.mem_primesBelow.mpr ⟨not_le.mp hlt, hp.1.2⟩)
    have hpz : p < z := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).1
    have hmr1 := mertensRough_ratio_eq (hz'.trans hz'p) hpz.le
    have hmr2 := mertensRough_ratio_eq hz' hz
    have hV_z' := (mertensRough_pos z₀ z').ne'
    have hV_z := (mertensRough_pos z₀ z).ne'
    have hV_p := (mertensRough_pos z₀ p).ne'
    have hMp_z := (mertensProd_pos z).ne'
    have hMp_z' := (mertensProd_pos z').ne'
    have h_ratio_eq : mertensRough z₀ p / mertensRough z₀ z' =
        (mertensRough z₀ z / mertensRough z₀ z') * (mertensProd p / mertensProd z) := by
      rw [← hmr1]
      field_simp [hV_z', hV_z, hV_p]
    dsimp [q]
    calc σ' * (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z') * g (L / Real.log (p : ℝ)))
        = σ' * ((mertensRough z₀ p / mertensRough z₀ z') / (p : ℝ) * g (L / Real.log (p : ℝ))) := by ring
      _ = σ' * (((mertensRough z₀ z / mertensRough z₀ z') * (mertensProd p / mertensProd z)) / (p : ℝ) *
            g (L / Real.log (p : ℝ))) := by rw [h_ratio_eq]
      _ = σ' * (mertensRough z₀ z / mertensRough z₀ z') *
            (mertensProd p / ((p : ℝ) * mertensProd z) * g (L / Real.log (p : ℝ))) := by ring
  rw [h_lhs_eq]
  have hmul := mul_le_mul_of_nonneg_left h_abel (mul_nonneg hσ'_nn hq_nn)
  obtain ⟨_, hσq_le, _⟩ := sigma_mertensRatio_diff hC₃ hC₃_nn hz₀ hz' hz hL hsmall
  have hlogz' : 0 < Real.log (z' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z'))
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hσ_pos : 0 < σ := div_pos hL hlogz
  have hlog_le : Real.log (z' : ℝ) ≤ Real.log (z : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < z')) (by exact_mod_cast hz)
  have hσ_le_σ' : σ ≤ σ' := div_le_div_of_nonneg_left hL.le hlogz' hlog_le
  have hint1_nn : 0 ≤ ∫ t in σ..σ', g t :=
    intervalIntegral.integral_nonneg hσ_le_σ' fun t ht ↦ hg_nn t ht
  have hint2_nn : 0 ≤ ∫ t in σ..σ', t * g t :=
    intervalIntegral.integral_nonneg hσ_le_σ' fun t ht ↦
      mul_nonneg (le_trans hσ_pos.le ht.1) (hg_nn t ht)
  have hgσ_nn : 0 ≤ g σ := hg_nn σ ⟨le_rfl, hσ_le_σ'⟩
  have h2σ : σ' * q ≤ 2 * σ := by
    have h2c : 2 * C₃ / Real.log (z' : ℝ) ≤ 1 := by
      calc 2 * C₃ / Real.log (z' : ℝ) = 2 * (C₃ / Real.log (z' : ℝ)) := by ring
        _ ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_left hsmall (by norm_num)
        _ = 1 := by norm_num
    nlinarith [hσq_le]
  have hterm1 : (σ' * q) * ((1 / σ) * ∫ t in σ..σ', g t) ≤
      (1 + 2 * C₃ / Real.log (z' : ℝ)) * ∫ t in σ..σ', g t := by
    have hcoeff : (σ' * q) * (1 / σ) ≤ 1 + 2 * C₃ / Real.log (z' : ℝ) := by
      rw [mul_one_div, div_le_iff₀ hσ_pos, mul_comm (1 + 2 * C₃ / Real.log (z' : ℝ)) σ]
      exact hσq_le
    calc (σ' * q) * ((1 / σ) * ∫ t in σ..σ', g t)
        = ((σ' * q) * (1 / σ)) * ∫ t in σ..σ', g t := by ring
      _ ≤ (1 + 2 * C₃ / Real.log (z' : ℝ)) * ∫ t in σ..σ', g t :=
        mul_le_mul_of_nonneg_right hcoeff hint1_nn
  have hterm2 : (σ' * q) * ((C₃ / Real.log (z : ℝ)) * g σ) ≤
      ((2 * C₃ / Real.log (z' : ℝ)) * σ) * g σ := by
    have hcoeff : (σ' * q) * (C₃ / Real.log (z : ℝ)) ≤ (2 * C₃ / Real.log (z' : ℝ)) * σ := by
      have h1 : C₃ / Real.log (z : ℝ) ≤ C₃ / Real.log (z' : ℝ) :=
        div_le_div_of_nonneg_left hC₃_nn hlogz' hlog_le
      calc (σ' * q) * (C₃ / Real.log (z : ℝ))
          ≤ (2 * σ) * (C₃ / Real.log (z' : ℝ)) :=
            mul_le_mul h2σ h1 (div_nonneg hC₃_nn hlogz.le) (by positivity)
        _ = (2 * C₃ / Real.log (z' : ℝ)) * σ := by ring
    calc (σ' * q) * ((C₃ / Real.log (z : ℝ)) * g σ)
        = ((σ' * q) * (C₃ / Real.log (z : ℝ))) * g σ := by ring
      _ ≤ ((2 * C₃ / Real.log (z' : ℝ)) * σ) * g σ :=
        mul_le_mul_of_nonneg_right hcoeff hgσ_nn
  have hterm3 : (σ' * q) * ((2 * C₃ / (σ * L)) * ∫ t in σ..σ', t * g t) ≤
      (4 * C₃ / L) * ∫ t in σ..σ', t * g t := by
    have hcoeff : (σ' * q) * (2 * C₃ / (σ * L)) ≤ 4 * C₃ / L := by
      calc (σ' * q) * (2 * C₃ / (σ * L))
          ≤ (2 * σ) * (2 * C₃ / (σ * L)) :=
            mul_le_mul_of_nonneg_right h2σ (by positivity)
        _ = 4 * C₃ / L := by field_simp [hσ_pos.ne', hL.ne']; ring
    calc (σ' * q) * ((2 * C₃ / (σ * L)) * ∫ t in σ..σ', t * g t)
        = ((σ' * q) * (2 * C₃ / (σ * L))) * ∫ t in σ..σ', t * g t := by ring
      _ ≤ (4 * C₃ / L) * ∫ t in σ..σ', t * g t :=
        mul_le_mul_of_nonneg_right hcoeff hint2_nn
  calc (σ' * q) * ∑ p ∈ z.primesBelow \ z'.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * g (L / Real.log (p : ℝ))
      ≤ (σ' * q) * ((1 / σ) * (∫ t in σ..σ', g t) + (C₃ / Real.log (z : ℝ)) * g σ +
          (2 * C₃ / (σ * L)) * (∫ t in σ..σ', t * g t)) := hmul
    _ = (σ' * q) * ((1 / σ) * (∫ t in σ..σ', g t)) +
          (σ' * q) * ((C₃ / Real.log (z : ℝ)) * g σ) +
          (σ' * q) * ((2 * C₃ / (σ * L)) * (∫ t in σ..σ', t * g t)) := by ring
    _ ≤ (1 + 2 * C₃ / Real.log (z' : ℝ)) * (∫ t in σ..σ', g t) +
          ((2 * C₃ / Real.log (z' : ℝ)) * σ) * g σ +
          (4 * C₃ / L) * (∫ t in σ..σ', t * g t) := add_le_add (add_le_add hterm1 hterm2) hterm3

private lemma riBoxRoughMainUpper_cut {D : ℝ} (hD : 1 ≤ D) {E : ℕ → ℝ}
    (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ z' z : ℕ} (hz₀ : 2 ≤ z₀) (hz' : z₀ ≤ z') (hz : z' ≤ z)
    (hzE : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ D)
    (h_all_lt : ∀ p ∈ z'.primesBelow \ z₀.primesBelow, (E p) ^ 3 < D) :
    riBoxRoughMainUpper D E z₀ z =
      riBoxRoughMainUpper D E z₀ z' -
        ∑ p ∈ (z.primesBelow \ z'.primesBelow).filter (fun p ↦ (E p) ^ 3 < D),
          (1 / (p : ℝ)) * riBoxRoughMainLower (D / E p) E z₀ p := by
  have hz'E : ∀ p ∈ z'.primesBelow \ z₀.primesBelow, E p ≤ D :=
    fun p hp ↦ hzE p (Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hz) Subset.rfl hp)
  have h1 := (riBoxRough_siftedCount_bounds_and_recursion hD hE_ge hz₀ (hz'.trans hz) hzE).2.1
  have h2 := (riBoxRough_siftedCount_bounds_and_recursion hD hE_ge hz₀ hz' hz'E).2.1
  have hsub : z'.primesBelow \ z₀.primesBelow ⊆ z.primesBelow \ z₀.primesBelow :=
    Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hz) Subset.rfl
  have hpart :
      (z.primesBelow \ z₀.primesBelow).filter (fun p ↦ (E p) ^ 3 < D) =
        (z'.primesBelow \ z₀.primesBelow).filter (fun p ↦ (E p) ^ 3 < D) ∪
          (z.primesBelow \ z'.primesBelow).filter (fun p ↦ (E p) ^ 3 < D) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨⟨hpz, hpp⟩, hnp₀⟩, hlt⟩
      by_cases hpz' : p < z'
      · left; exact ⟨⟨⟨hpz', hpp⟩, hnp₀⟩, hlt⟩
      · right; exact ⟨⟨⟨hpz, hpp⟩, fun h ↦ hpz' h.1⟩, hlt⟩
    · rintro (⟨⟨⟨hpz', hpp⟩, hnp₀⟩, hlt⟩ | ⟨⟨⟨hpz, hpp⟩, hnpz'⟩, hlt⟩)
      · exact ⟨⟨⟨lt_of_lt_of_le hpz' hz, hpp⟩, hnp₀⟩, hlt⟩
      · refine ⟨⟨⟨hpz, hpp⟩, fun h ↦ hnpz' ⟨lt_of_lt_of_le h.1 hz', h.2⟩⟩, hlt⟩
  have hdisj : Disjoint
      ((z'.primesBelow \ z₀.primesBelow).filter (fun p ↦ (E p) ^ 3 < D))
      ((z.primesBelow \ z'.primesBelow).filter (fun p ↦ (E p) ^ 3 < D)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesBelow] at hp1 hp2
    exact hp2.1.2 hp1.1.1
  have hfilt : (z'.primesBelow \ z₀.primesBelow).filter (fun p ↦ (E p) ^ 3 < D) =
      z'.primesBelow \ z₀.primesBelow :=
    Finset.filter_true_of_mem h_all_lt
  rw [h1, h2, hpart, Finset.sum_union hdisj, hfilt]
  ring

private lemma riBoxRoughMainLower_cut {D : ℝ} (hD : 1 ≤ D) {E : ℕ → ℝ}
    (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ z' z : ℕ} (hz₀ : 2 ≤ z₀) (hz' : z₀ ≤ z') (hz : z' ≤ z)
    (hzE : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ D) :
    riBoxRoughMainLower D E z₀ z =
      riBoxRoughMainLower D E z₀ z' -
        ∑ p ∈ z.primesBelow \ z'.primesBelow,
          (1 / (p : ℝ)) * riBoxRoughMainUpper (D / E p) E z₀ p := by
  have hz'E : ∀ p ∈ z'.primesBelow \ z₀.primesBelow, E p ≤ D :=
    fun p hp ↦ hzE p (Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hz) Subset.rfl hp)
  have h1 := (riBoxRough_siftedCount_bounds_and_recursion hD hE_ge hz₀ (hz'.trans hz) hzE).2.2.1
  have h2 := (riBoxRough_siftedCount_bounds_and_recursion hD hE_ge hz₀ hz' hz'E).2.2.1
  have hpart : z.primesBelow \ z₀.primesBelow =
      (z'.primesBelow \ z₀.primesBelow) ∪ (z.primesBelow \ z'.primesBelow) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_union, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨hpz, hpp⟩, hnp₀⟩
      by_cases hpz' : p < z'
      · left; exact ⟨⟨hpz', hpp⟩, hnp₀⟩
      · right; exact ⟨⟨hpz, hpp⟩, fun h ↦ hpz' h.1⟩
    · rintro (⟨⟨hpz', hpp⟩, hnp₀⟩ | ⟨⟨hpz, hpp⟩, hnpz'⟩)
      · exact ⟨⟨lt_of_lt_of_le hpz' hz, hpp⟩, hnp₀⟩
      · exact ⟨⟨hpz, hpp⟩, fun h ↦ hnpz' ⟨lt_of_lt_of_le h.1 hz', h.2⟩⟩
  have hdisj : Disjoint (z'.primesBelow \ z₀.primesBelow) (z.primesBelow \ z'.primesBelow) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_sdiff, Nat.mem_primesBelow] at hp1 hp2
    exact hp2.2 hp1.1
  rw [h1, h2, hpart, Finset.sum_union hdisj]
  ring

private lemma all_cube_lt_of_sigma_ge_three {D η : ℝ} (hD : 1 ≤ D) (hη : 0 < η)
    {E : ℕ → ℝ} {z₀ z : ℕ} (_hz : z₀ ≤ z)
    (hE_le : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ (p : ℝ) ^ (1 + η))
    (hσ : 3 ≤ σBox D η z) :
    ∀ p ∈ z.primesBelow \ z₀.primesBelow, (E p) ^ 3 < D := by
  intro p hp
  have hp_mem := (Finset.mem_sdiff.mp hp).1
  obtain ⟨hpz, hpp⟩ := Nat.mem_primesBelow.mp hp_mem
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hEp_le := hE_le p hp
  have hp_lt_z : (p : ℝ) < (z : ℝ) := by exact_mod_cast hpz
  have h_rpow : (p : ℝ) ^ (1 + η) < (z : ℝ) ^ (1 + η) :=
    Real.rpow_lt_rpow hp_pos.le hp_lt_z (by linarith)
  have hEp_lt : E p < (z : ℝ) ^ (1 + η) := lt_of_le_of_lt hEp_le h_rpow
  have h1z : 1 < z := by have := hpp.one_lt; omega
  have hz_pow3 : ((z : ℝ) ^ (1 + η)) ^ 3 ≤ D := by
    have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast h1z)
    have h1 : 3 * ((1 + η) * Real.log (z : ℝ)) ≤ Real.log D := by
      unfold σBox at hσ
      exact (le_div_iff₀ (mul_pos (by linarith) hlogz)).mp hσ
    calc ((z : ℝ) ^ (1 + η)) ^ 3
        = ((z : ℝ) ^ (1 + η)) ^ (3 : ℝ) := by norm_cast
      _ = Real.exp (3 * ((1 + η) * Real.log (z : ℝ))) := by
          rw [Real.rpow_def_of_pos (Real.rpow_pos_of_pos hz_pos _),
            Real.log_rpow hz_pos]; ring_nf
      _ ≤ Real.exp (Real.log D) := Real.exp_le_exp.mpr h1
      _ = D := Real.exp_log (lt_of_lt_of_le zero_lt_one hD)
  rcases le_or_gt (E p) 0 with hEp_le0 | hEp_pos
  · have : (E p) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (E p)]
    linarith
  · have hEp_cube : (E p) ^ 3 < ((z : ℝ) ^ (1 + η)) ^ 3 :=
      pow_lt_pow_left₀ hEp_lt hEp_pos.le (by norm_num)
    exact lt_of_lt_of_le hEp_cube hz_pow3

private lemma all_Ep_le_D_div_Ep_of_sigma_ge_two {D η : ℝ} (hD : 1 ≤ D) (hη : 0 < η)
    {E : ℕ → ℝ} (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ z p : ℕ} (_hz₀ : 2 ≤ z₀) (hp : p ∈ z.primesBelow \ z₀.primesBelow)
    (hE_le : ∀ q ∈ z.primesBelow \ z₀.primesBelow, E q ≤ (q : ℝ) ^ (1 + η))
    (hσ : 2 ≤ σBox D η z) :
    (∀ q ∈ p.primesBelow \ z₀.primesBelow, E q ≤ D / E p) ∧
    E p ≤ D := by
  have hp_mem := (Finset.mem_sdiff.mp hp).1
  obtain ⟨hpz, hpp⟩ := Nat.mem_primesBelow.mp hp_mem
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have h1z : 1 < z := by have := hpp.one_lt; omega
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast h1z)
  have h1 : 2 * ((1 + η) * Real.log (z : ℝ)) ≤ Real.log D := by
    unfold σBox at hσ
    exact (le_div_iff₀ (mul_pos (by linarith) hlogz)).mp hσ
  have hz_pow2 : ((z : ℝ) ^ (1 + η)) ^ 2 ≤ D := by
    calc ((z : ℝ) ^ (1 + η)) ^ 2
        = ((z : ℝ) ^ (1 + η)) ^ (2 : ℝ) := by norm_cast
      _ = Real.exp (2 * ((1 + η) * Real.log (z : ℝ))) := by
          rw [Real.rpow_def_of_pos (Real.rpow_pos_of_pos hz_pos _),
            Real.log_rpow hz_pos]; ring_nf
      _ ≤ Real.exp (Real.log D) := Real.exp_le_exp.mpr h1
      _ = D := Real.exp_log (lt_of_lt_of_le zero_lt_one hD)
  have hEp_pos : 0 < E p := lt_of_lt_of_le (by exact_mod_cast hpp.pos) (hE_ge p hpp.pos)
  have hEp_lt_z : E p < (z : ℝ) ^ (1 + η) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    exact lt_of_le_of_lt (hE_le p hp)
      (Real.rpow_lt_rpow hp_pos.le (by exact_mod_cast hpz) (by linarith))
  have hEp_le_D : E p ≤ D := by
    have hz1 : (1 : ℝ) ≤ (z : ℝ) ^ (1 + η) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ z)) (by linarith)
    calc E p ≤ (z : ℝ) ^ (1 + η) := hEp_lt_z.le
      _ ≤ ((z : ℝ) ^ (1 + η)) ^ 2 := by nlinarith
      _ ≤ D := hz_pow2
  refine ⟨fun q hq ↦ ?_, hEp_le_D⟩
  have hq_sub : q ∈ z.primesBelow \ z₀.primesBelow :=
    Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hpz.le) Subset.rfl hq
  have hqp : (q : ℝ) < (z : ℝ) := by
    exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hq_sub).1).1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hq).1).2.pos
  have hEq_lt : E q < (z : ℝ) ^ (1 + η) :=
    lt_of_le_of_lt (hE_le q hq_sub) (Real.rpow_lt_rpow hq_pos.le hqp (by linarith))
  rw [le_div_iff₀ hEp_pos]
  calc E q * E p ≤ (z : ℝ) ^ (1 + η) * (z : ℝ) ^ (1 + η) :=
        mul_le_mul hEq_lt.le hEp_lt_z.le hEp_pos.le (Real.rpow_nonneg hz_pos.le _)
    _ = ((z : ℝ) ^ (1 + η)) ^ 2 := by ring
    _ ≤ D := hz_pow2

private lemma deltaPlus_z0_le {D η : ℝ} (hD : 1 ≤ D) {E : ℕ → ℝ}
    (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ : ℕ} (hz₀ : 2 ≤ z₀) (hσ : 1 ≤ σBox D η z₀) :
    deltaPlus D η E z₀ z₀ ≤ 0 := by
  have hrec := (riBoxRough_siftedCount_bounds_and_recursion hD hE_ge hz₀ le_rfl
    (fun p hp ↦ by simp at hp)).2.1
  simp only [Finset.sdiff_self, Finset.filter_empty, Finset.sum_empty, sub_zero] at hrec
  have hV : mertensRough z₀ z₀ = 1 := by simp [mertensRough]
  obtain ⟨_, _, hU_ge1, _, _, _⟩ := riPhi_continuous_mono_and_range
  unfold deltaPlus
  rw [hrec, hV, div_one]
  linarith [hU_ge1 (σBox D η z₀) hσ]

private lemma deltaMinus_z0_le {D η : ℝ} (hD : 1 ≤ D) {E : ℕ → ℝ}
    (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ : ℕ} (hz₀ : 2 ≤ z₀) (hσ : 2 ≤ σBox D η z₀) :
    deltaMinus D η E z₀ z₀ ≤ 0 := by
  have hrec := (riBoxRough_siftedCount_bounds_and_recursion hD hE_ge hz₀ le_rfl
    (fun p hp ↦ by simp at hp)).2.2.1
  simp only [Finset.sdiff_self, Finset.sum_empty, sub_zero] at hrec
  have hV : mertensRough z₀ z₀ = 1 := by simp [mertensRough]
  obtain ⟨_, _, _, _, _, hL_le1⟩ := riPhi_continuous_mono_and_range
  unfold deltaMinus
  rw [hrec, hV, div_one]
  linarith [hL_le1 (σBox D η z₀) hσ]

private lemma riBoxRoughMainUpper_cut_tail_eq {D : ℝ} (_hD : 1 ≤ D) {E : ℕ → ℝ}
    (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ q : ℕ} (_hz₀ : 2 ≤ z₀) (hq : z₀ ≤ q) :
    riBoxRoughMainUpper D E z₀ q =
      riBoxRoughMainUpper D E z₀ (max z₀ (min q (Nat.ceil (D ^ (1 / 3 : ℝ))))) := by
  set q_top := max z₀ (min q (Nat.ceil (D ^ (1 / 3 : ℝ))))
  have hq_top_le : q_top ≤ q := max_le hq (min_le_left q _)
  unfold riBoxRoughMainUpper
  congr 1
  ext d
  simp only [riBoxRoughUpperSet, riBoxUpperSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hd1, hd_floor⟩, hdsq, hdpf, hdu⟩, hd_z₀⟩
    refine ⟨⟨⟨hd1, hd_floor⟩, hdsq, fun p hp ↦ ?_, hdu⟩, hd_z₀⟩
    have hp_lt_q : p < q := hdpf p hp
    have hp_mem_desc : p ∈ riDescPrimes d := by simp [riDescPrimes, hp]
    have hlen_pos : 0 < (riDescPrimes d).length := List.length_pos_of_mem hp_mem_desc
    set p₀ := (riDescPrimes d)[0]'hlen_pos
    have hp₀_ge : p ≤ p₀ := by
      have hpw : (riDescPrimes d).Pairwise (· ≥ ·) := Finset.pairwise_sort _ _
      rw [List.pairwise_iff_getElem] at hpw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp_mem_desc
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact le_rfl
      · exact hpw 0 i hlen_pos hi hi0
    have hp₀_prime : p₀.Prime := by
      have hp₀_mem : p₀ ∈ riDescPrimes d := List.getElem_mem hlen_pos
      have : p₀ ∈ d.primeFactors := by simpa [riDescPrimes] using hp₀_mem
      exact Nat.prime_of_mem_primeFactors this
    have hu0 := hdu 0 hlen_pos (by decide)
    simp only [List.take_zero, List.map_nil, List.prod_nil, one_mul] at hu0
    have hp_ge1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).pos
    have hp₀_le_E : (p₀ : ℝ) ≤ E p₀ := hE_ge p₀ hp₀_prime.pos
    have hp_le_E : (p : ℝ) ≤ E p₀ := le_trans (by exact_mod_cast hp₀_ge) hp₀_le_E
    have hp_cube : (p : ℝ) ^ 3 < D := by
      have hp_pos : (0 : ℝ) ≤ (p : ℝ) := by positivity
      exact lt_of_le_of_lt (pow_le_pow_left₀ hp_pos hp_le_E 3) hu0
    have hp_rpow : (p : ℝ) < D ^ (1 / 3 : ℝ) := by
      have h_eq : (p : ℝ) = ((p : ℝ) ^ 3) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [h_eq]
      exact Real.rpow_lt_rpow (by positivity) hp_cube (by norm_num)
    have hp_lt_ceil : p < Nat.ceil (D ^ (1 / 3 : ℝ)) := by
      rw [← Nat.cast_lt (α := ℝ)]
      exact lt_of_lt_of_le hp_rpow (Nat.le_ceil _)
    exact lt_of_lt_of_le (lt_min hp_lt_q hp_lt_ceil) (le_max_right _ _)
  · rintro ⟨⟨⟨hd1, hd_floor⟩, hdsq, hdpf, hdu⟩, hd_z₀⟩
    exact ⟨⟨⟨hd1, hd_floor⟩, hdsq, fun p hp ↦ lt_of_lt_of_le (hdpf p hp) hq_top_le, hdu⟩, hd_z₀⟩

private lemma mertensRough_cut_ratio_le
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    {z₀ w z : ℕ} (hz₀ : 2 ≤ z₀) (hw : z₀ ≤ w) (hz : w ≤ z) :
    mertensRough z₀ w / mertensRough z₀ z ≤
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)) := by
  have heq : mertensRough z₀ w / mertensRough z₀ z = mertensProd w / mertensProd z :=
    mertensRough_ratio_eq hw hz
  rw [heq]
  exact (hC₃ w z (hz₀.trans hw) hz).2

private lemma extra_strip_measure_le
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_ge1 : 1 ≤ C₃)
    {η D : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 10) (hD : 1 ≤ D)
    {E : ℕ → ℝ} (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ z : ℕ} (hz₀_ge : 100 ≤ z₀) (hz : z₀ ≤ z)
    (hZ_log : C₃ / Real.log (z₀ : ℝ) ≤ 1 / 8)
    (hσ_lo : 1 ≤ σBox D η z) (hσ_hi : σBox D η z < 3) :
    let z'' := max z₀ ⌊D ^ (1 / (3 * (1 + η)))⌋₊
    z'' ≤ z ∧
    ∑ p ∈ (z.primesBelow \ z''.primesBelow).filter (fun p ↦ (E p) ^ 3 < D),
        mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z) ≤
      6 * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) := by
  intro z''
  have hz₀2 : 2 ≤ z₀ := by omega
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hlogz₀ : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hD_lt_z3 : D ^ (1 / (3 * (1 + η))) < (z : ℝ) := by
    have hlogD : Real.log D < 3 * (1 + η) * Real.log (z : ℝ) := by
      unfold σBox at hσ_hi
      have h1 := (div_lt_iff₀ (mul_pos (by linarith) hlogz)).mp hσ_hi
      linarith
    calc D ^ (1 / (3 * (1 + η)))
        = Real.exp (Real.log D / (3 * (1 + η))) := by
          rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hD)]; ring_nf
      _ < Real.exp (Real.log (z : ℝ)) := by
          apply Real.exp_lt_exp.mpr
          rw [div_lt_iff₀ (by linarith : 0 < 3 * (1 + η))]
          linarith
      _ = (z : ℝ) := Real.exp_log hz_pos
  have hfl_le_z : ⌊D ^ (1 / (3 * (1 + η)))⌋₊ ≤ z := by
    exact_mod_cast (Nat.floor_le (Real.rpow_nonneg (by linarith) _)).trans hD_lt_z3.le
  have hz''_le_z : z'' ≤ z := max_le hz hfl_le_z
  have hz₀_le_z'' : z₀ ≤ z'' := le_max_left _ _
  refine ⟨hz''_le_z, ?_⟩
  set z_hi := max z'' (min z (Nat.ceil (D ^ (1 / 3 : ℝ))))
  have hz''_le_zhi : z'' ≤ z_hi := le_max_left _ _
  have hzhi_le_z : z_hi ≤ z := max_le hz''_le_z (min_le_left _ _)
  have hsub : (z.primesBelow \ z''.primesBelow).filter (fun p ↦ (E p) ^ 3 < D) ⊆
      z_hi.primesBelow \ z''.primesBelow := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesBelow] at hp ⊢
    rcases hp with ⟨⟨⟨hpz, hpp⟩, hnpz''⟩, hEp_cube⟩
    have hp_ge1 : 1 ≤ p := hpp.pos
    have hp_cube : (p : ℝ) ^ 3 < D := by
      have hp_pos : (0 : ℝ) ≤ (p : ℝ) := by positivity
      exact lt_of_le_of_lt (pow_le_pow_left₀ hp_pos (hE_ge p hp_ge1) 3) hEp_cube
    have hp_rpow : (p : ℝ) < D ^ (1 / 3 : ℝ) := by
      have h_eq : (p : ℝ) = ((p : ℝ) ^ 3) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [h_eq]; exact Real.rpow_lt_rpow (by positivity) hp_cube (by norm_num)
    have hp_ceil : p < Nat.ceil (D ^ (1 / 3 : ℝ)) := by
      rw [← Nat.cast_lt (α := ℝ)]
      exact lt_of_lt_of_le hp_rpow (Nat.le_ceil _)
    have hp_zhi : p < z_hi := lt_of_lt_of_le (lt_min hpz hp_ceil) (le_max_right _ _)
    exact ⟨⟨hp_zhi, hpp⟩, hnpz''⟩
  have hsum_le :
      ∑ p ∈ (z.primesBelow \ z''.primesBelow).filter (fun p ↦ (E p) ^ 3 < D),
          mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z) ≤
        ∑ p ∈ z_hi.primesBelow \ z''.primesBelow,
          mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ ?_
    exact div_nonneg (mertensRough_pos z₀ p).le
      (mul_nonneg (by positivity) (mertensRough_pos z₀ z).le)
  have hsum_eq :
      ∑ p ∈ z_hi.primesBelow \ z''.primesBelow,
          mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z) =
        (mertensRough z₀ z_hi / mertensRough z₀ z) *
          (mertensRough z₀ z'' / mertensRough z₀ z_hi - 1) := by
    have h1 := sum_mertensRough_sdiff_eq (hz₀_le_z''.trans hz''_le_zhi) hzhi_le_z
    have h2 := sum_mertensRough_sdiff_eq hz₀_le_z'' hz''_le_zhi
    have hV_hi := (mertensRough_pos z₀ z_hi).ne'
    have hV_z := (mertensRough_pos z₀ z).ne'
    calc ∑ p ∈ z_hi.primesBelow \ z''.primesBelow,
            mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z)
        = (mertensRough z₀ z_hi / mertensRough z₀ z) *
            ∑ p ∈ z_hi.primesBelow \ z''.primesBelow,
              mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z_hi) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          field_simp [hV_hi, hV_z]
      _ = (mertensRough z₀ z_hi / mertensRough z₀ z) *
            (mertensRough z₀ z'' / mertensRough z₀ z_hi - 1) := by rw [h2]
  have hrhs_nn : 0 ≤ 6 * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) := by positivity
  rcases eq_or_lt_of_le hz''_le_zhi with h_eq | h_lt
  · rw [← h_eq, Finset.sdiff_self, Finset.sum_empty] at hsum_le
    exact hsum_le.trans hrhs_nn
  · have hzhi_eq : z_hi = min z (Nat.ceil (D ^ (1 / 3 : ℝ))) := by
      unfold z_hi at h_lt ⊢
      rcases max_choice z'' (min z (Nat.ceil (D ^ (1 / 3 : ℝ)))) with hm | hm
      · omega
      · exact hm
    have hzhi_pos : (0 : ℝ) < (z_hi : ℝ) := by exact_mod_cast (by omega : 0 < z_hi)
    have hlogzhi : 0 < Real.log (z_hi : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z_hi))
    have hz''_pos : (0 : ℝ) < (z'' : ℝ) := by exact_mod_cast (by omega : 0 < z'')
    have hlogz'' : 0 < Real.log (z'' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z''))
    have hlogz''_ge : Real.log (z₀ : ℝ) ≤ Real.log (z'' : ℝ) :=
      Real.log_le_log hz₀_pos (by exact_mod_cast hz₀_le_z'')
    have hlogzhi_ge : Real.log (z₀ : ℝ) ≤ Real.log (z_hi : ℝ) :=
      hlogz''_ge.trans (Real.log_le_log hz''_pos (by exact_mod_cast hz''_le_zhi))
    -- 1. Ratio mertensRough z₀ z_hi / mertensRough z₀ z ≤ 4
    have h_ratio1 : mertensRough z₀ z_hi / mertensRough z₀ z ≤ 4 := by
      have hmr := mertensRough_cut_ratio_le hC₃ hz₀2 (hz₀_le_z''.trans hz''_le_zhi) hzhi_le_z
      have hc_hi : C₃ / Real.log (z_hi : ℝ) ≤ 1 / 8 :=
        (div_le_div_of_nonneg_left (by positivity) hlogz₀ hlogzhi_ge).trans hZ_log
      have hlog_ratio : Real.log (z : ℝ) / Real.log (z_hi : ℝ) ≤ 3 := by
        rcases eq_or_lt_of_le hzhi_le_z with hzhi_eq_z | hzhi_lt_z
        · rw [hzhi_eq_z, div_self hlogz.ne']; norm_num
        · have hzhi_ceil : z_hi = Nat.ceil (D ^ (1 / 3 : ℝ)) := by
            rw [hzhi_eq] at hzhi_lt_z ⊢
            rcases min_choice z (Nat.ceil (D ^ (1 / 3 : ℝ))) with h | h
            · omega
            · exact h
          have hD3_le_zhi : D ^ (1 / 3 : ℝ) ≤ (z_hi : ℝ) := by
            rw [hzhi_ceil]; exact Nat.le_ceil _
          have hlogD3_le : Real.log D / 3 ≤ Real.log (z_hi : ℝ) := by
            have h1 : Real.log (D ^ (1 / 3 : ℝ)) ≤ Real.log (z_hi : ℝ) :=
              Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hD3_le_zhi
            rwa [Real.log_rpow (by linarith), mul_comm, ← div_eq_mul_one_div] at h1
          have hlogz_le_D : (1 + η) * Real.log (z : ℝ) ≤ Real.log D := by
            unfold σBox at hσ_lo
            have h1 := (le_div_iff₀ (mul_pos (by linarith) hlogz)).mp hσ_lo
            linarith
          rw [div_le_iff₀ hlogzhi]
          have hlogz_le : Real.log (z : ℝ) ≤ Real.log D := by nlinarith
          linarith
      calc mertensRough z₀ z_hi / mertensRough z₀ z
          ≤ (Real.log (z : ℝ) / Real.log (z_hi : ℝ)) * (1 + C₃ / Real.log (z_hi : ℝ)) := hmr
        _ ≤ 3 * (1 + 1 / 8) := by gcongr
        _ ≤ 4 := by norm_num
    have hD3_gt_z0 : (z₀ : ℝ) < D ^ (1 / 3 : ℝ) := by
      have hceil_gt : z₀ < Nat.ceil (D ^ (1 / 3 : ℝ)) := by
        have : z₀ < z_hi := lt_of_le_of_lt hz₀_le_z'' h_lt
        rw [hzhi_eq] at this
        exact lt_of_lt_of_le this (min_le_right _ _)
      exact_mod_cast (Nat.lt_ceil.mp hceil_gt)
    have hD_gt_1 : 1 < D := by
      have : (1 : ℝ) < D ^ (1 / 3 : ℝ) := lt_of_le_of_lt (by exact_mod_cast (by omega : 1 ≤ z₀)) hD3_gt_z0
      by_contra hD1
      push Not at hD1
      have : D ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one (by linarith) hD1 (by norm_num)
      linarith
    have hzhi_le_ceil : (z_hi : ℝ) ≤ D ^ (1 / 3 : ℝ) + 1 := by
      have h1 : z_hi ≤ Nat.ceil (D ^ (1 / 3 : ℝ)) := by
        rw [hzhi_eq]; exact min_le_right _ _
      have h2 : ((Nat.ceil (D ^ (1 / 3 : ℝ)) : ℕ) : ℝ) < D ^ (1 / 3 : ℝ) + 1 :=
        Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)
      exact (by exact_mod_cast h1 : (z_hi : ℝ) ≤ _).trans h2.le
    have hlogzhi_ub : Real.log (z_hi : ℝ) ≤ Real.log D / 3 + 1 / (z'' : ℝ) := by
      have hD3_ge_z'' : (z'' : ℝ) < D ^ (1 / 3 : ℝ) := by
        have h_ceil : z_hi ≤ Nat.ceil (D ^ (1 / 3 : ℝ)) := by rw [hzhi_eq]; exact min_le_right _ _
        have h2 : z'' < Nat.ceil (D ^ (1 / 3 : ℝ)) := lt_of_lt_of_le h_lt h_ceil
        exact_mod_cast (Nat.lt_ceil.mp h2)
      have hlog_add : Real.log (D ^ (1 / 3 : ℝ) + 1) ≤ Real.log (D ^ (1 / 3 : ℝ)) + 1 / (z'' : ℝ) := by
        have hD3_pos : 0 < D ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
        have h1 : Real.log (D ^ (1 / 3 : ℝ) + 1) - Real.log (D ^ (1 / 3 : ℝ)) =
            Real.log (1 + 1 / (D ^ (1 / 3 : ℝ))) := by
          rw [← Real.log_div (by linarith) hD3_pos.ne']
          congr 1; field_simp
        have h2 : Real.log (1 + 1 / (D ^ (1 / 3 : ℝ))) ≤ 1 / (D ^ (1 / 3 : ℝ)) := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (D ^ (1 / 3 : ℝ)))]
        have h3 : 1 / (D ^ (1 / 3 : ℝ)) ≤ 1 / (z'' : ℝ) :=
          one_div_le_one_div_of_le hz''_pos hD3_ge_z''.le
        linarith
      have hlog_mono : Real.log (z_hi : ℝ) ≤ Real.log (D ^ (1 / 3 : ℝ) + 1) :=
        Real.log_le_log hzhi_pos hzhi_le_ceil
      have hlog_pow : Real.log (D ^ (1 / 3 : ℝ)) = Real.log D / 3 := by
        rw [Real.log_rpow (by linarith)]; ring
      linarith
    have hlogz''_lb : Real.log D / (3 * (1 + η)) - 2 / (z'' : ℝ) ≤ Real.log (z'' : ℝ) := by
      have hD_eta_lt : D ^ (1 / (3 * (1 + η))) < (z'' : ℝ) + 1 := by
        exact_mod_cast (Nat.lt_floor_add_one (D ^ (1 / (3 * (1 + η))))).trans_le
          (by exact_mod_cast (Nat.add_le_add_right (le_max_right z₀ _) 1))
      have hlog_le1 : Real.log D / (3 * (1 + η)) ≤ Real.log ((z'' : ℝ) + 1) := by
        have h1 : Real.log (D ^ (1 / (3 * (1 + η)))) ≤ Real.log ((z'' : ℝ) + 1) :=
          Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hD_eta_lt.le
        rwa [Real.log_rpow (by linarith), mul_comm, ← div_eq_mul_one_div] at h1
      have hlog_le2 : Real.log ((z'' : ℝ) + 1) - Real.log (z'' : ℝ) ≤ 1 / (z'' : ℝ) := by
        rw [← Real.log_div (by linarith) hz''_pos.ne']
        have heq : ((z'' : ℝ) + 1) / (z'' : ℝ) = 1 + 1 / (z'' : ℝ) := by
          field_simp [hz''_pos.ne']
        rw [heq]
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (z'' : ℝ))]
      have h_cmp : 1 / (z'' : ℝ) ≤ 2 / (z'' : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hz''_pos.le
      linarith
    have hlogD_lb : Real.log D / (3 * (1 + η)) ≤ Real.log (z'' : ℝ) + 2 / (z'' : ℝ) := by
      linarith [hlogz''_lb]
    have hlogz0_ge4 : (4 : ℝ) ≤ Real.log (z₀ : ℝ) := by
      have he4 : Real.exp 4 < 100 := by
        have := exp_four_le_80; linarith
      have h100 : (100 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast hz₀_ge
      calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
        _ ≤ Real.log (z₀ : ℝ) := Real.log_le_log (Real.exp_pos 4) (he4.le.trans h100)
    have h_ratio2_log : Real.log (z_hi : ℝ) / Real.log (z'' : ℝ) ≤
        (1 + η) + 4 / Real.log (z₀ : ℝ) := by
      have h_num : Real.log (z_hi : ℝ) ≤ (1 + η) * Real.log (z'' : ℝ) + 4 / (z'' : ℝ) := by
        have h1 : Real.log D / 3 = (1 + η) * (Real.log D / (3 * (1 + η))) := by
          field_simp [show (1 + η) ≠ 0 by linarith]
        have h2 : (1 + η) * (Real.log D / (3 * (1 + η))) ≤ (1 + η) * (Real.log (z'' : ℝ) + 2 / (z'' : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogD_lb (by linarith)
        have h_inv_nn : 0 ≤ 1 / (z'' : ℝ) := by positivity
        have h3 : (1 + η) * (2 / (z'' : ℝ)) + 1 / (z'' : ℝ) ≤ 4 / (z'' : ℝ) := by
          have : 2 * (1 + η) + 1 ≤ 4 := by linarith
          calc (1 + η) * (2 / (z'' : ℝ)) + 1 / (z'' : ℝ)
              = (2 * (1 + η) + 1) * (1 / (z'' : ℝ)) := by ring
            _ ≤ 4 * (1 / (z'' : ℝ)) := mul_le_mul_of_nonneg_right this h_inv_nn
            _ = 4 / (z'' : ℝ) := by ring
        linarith
      rw [div_le_iff₀ hlogz'']
      have h3 : 4 / (z'' : ℝ) ≤ (4 / Real.log (z₀ : ℝ)) * Real.log (z'' : ℝ) := by
        have h_1_le_logz : (1 : ℝ) ≤ Real.log (z'' : ℝ) := by
          calc (1 : ℝ) ≤ 4 := by norm_num
            _ ≤ Real.log (z₀ : ℝ) := hlogz0_ge4
            _ ≤ Real.log (z'' : ℝ) := hlogz''_ge
        calc 4 / (z'' : ℝ) ≤ 4 / Real.log (z₀ : ℝ) := by
              have hlog_le_z'' : Real.log (z₀ : ℝ) ≤ (z'' : ℝ) :=
                (by linarith [Real.log_le_sub_one_of_pos hz₀_pos] : Real.log (z₀ : ℝ) ≤ (z₀ : ℝ)).trans
                  (by exact_mod_cast hz₀_le_z'')
              exact div_le_div_of_nonneg_left (by norm_num) hlogz₀ hlog_le_z''
          _ = (4 / Real.log (z₀ : ℝ)) * 1 := (mul_one _).symm
          _ ≤ (4 / Real.log (z₀ : ℝ)) * Real.log (z'' : ℝ) :=
              mul_le_mul_of_nonneg_left h_1_le_logz (by positivity)
      linarith
    set c₀ := C₃ / Real.log (z₀ : ℝ)
    set l₀ := 1 / Real.log (z₀ : ℝ)
    have hc₀_nn : 0 ≤ c₀ := by positivity
    have hl₀_nn : 0 ≤ l₀ := by positivity
    have h_ratio2 : mertensRough z₀ z'' / mertensRough z₀ z_hi - 1 ≤ η + (4 * C₃ + 4) / Real.log (z₀ : ℝ) := by
      have hmr := mertensRough_cut_ratio_le hC₃ hz₀2 hz₀_le_z'' hz''_le_zhi
      have hc_z'' : C₃ / Real.log (z'' : ℝ) ≤ c₀ :=
        div_le_div_of_nonneg_left (by positivity) hlogz₀ hlogz''_ge
      have h_mul_ub :
          (Real.log (z_hi : ℝ) / Real.log (z'' : ℝ)) * (1 + C₃ / Real.log (z'' : ℝ)) ≤
            ((1 + η) + 4 * l₀) * (1 + c₀) := by
        have h_log_ub : Real.log (z_hi : ℝ) / Real.log (z'' : ℝ) ≤ (1 + η) + 4 * l₀ := by
          rw [show 4 * l₀ = 4 / Real.log (z₀ : ℝ) by dsimp [l₀]; ring]
          exact h_ratio2_log
        exact mul_le_mul h_log_ub (by linarith) (by positivity) (by positivity)
      have h_extra : ((1 + η) + 4 * l₀) * c₀ ≤ 3 * c₀ := by
        have h1 : (1 + η) + 4 * l₀ ≤ 3 := by
          have : 4 * l₀ ≤ 1 := by
            dsimp [l₀]; rw [mul_one_div, div_le_one hlogz₀]; exact hlogz0_ge4
          linarith
        exact mul_le_mul_of_nonneg_right h1 hc₀_nn
      have h_rhs_eq : η + (4 * C₃ + 4) / Real.log (z₀ : ℝ) = η + 4 * c₀ + 4 * l₀ := by
        dsimp [c₀, l₀]; ring
      rw [h_rhs_eq]
      linarith
    have h_diff_nn : 0 ≤ mertensRough z₀ z'' / mertensRough z₀ z_hi - 1 := by
      have := sum_mertensRough_sdiff_eq hz₀_le_z'' hz''_le_zhi
      rw [← this]
      refine Finset.sum_nonneg fun p _ ↦ ?_
      exact div_nonneg (mertensRough_pos z₀ p).le
        (mul_nonneg (by positivity) (mertensRough_pos z₀ z_hi).le)
    have h_final : (mertensRough z₀ z_hi / mertensRough z₀ z) *
        (mertensRough z₀ z'' / mertensRough z₀ z_hi - 1) ≤
        4 * (η + (4 * C₃ + 4) / Real.log (z₀ : ℝ)) :=
      mul_le_mul h_ratio1 h_ratio2 h_diff_nn (by norm_num)
    have h_step2 : 4 * (η + (4 * C₃ + 4) / Real.log (z₀ : ℝ)) ≤
        6 * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) := by
      have h1 : 4 * (η + 4 * c₀ + 4 * l₀) ≤ 6 * (η + 8 * c₀ + 6 * l₀) := by linarith
      have h2 : η + (4 * C₃ + 4) / Real.log (z₀ : ℝ) = η + 4 * c₀ + 4 * l₀ := by
        dsimp [c₀, l₀]; ring
      have h3 : η + (8 * C₃ + 6) / Real.log (z₀ : ℝ) = η + 8 * c₀ + 6 * l₀ := by
        dsimp [c₀, l₀]; ring
      rw [h2, h3]; exact h1
    calc ∑ p ∈ (z.primesBelow \ z''.primesBelow).filter (fun p ↦ (E p) ^ 3 < D),
            mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z)
        ≤ ∑ p ∈ z_hi.primesBelow \ z''.primesBelow,
            mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z) := hsum_le
      _ = (mertensRough z₀ z_hi / mertensRough z₀ z) *
            (mertensRough z₀ z'' / mertensRough z₀ z_hi - 1) := hsum_eq
      _ ≤ 4 * (η + (4 * C₃ + 4) / Real.log (z₀ : ℝ)) := h_final
      _ ≤ 6 * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) := h_step2


private lemma riPhiUpper_sub_one_le_sixty_exp {s : ℝ} (hs : 3 ≤ s) :
    riPhiUpper s - 1 ≤ 60 * Real.exp (-s) := by
  rcases le_or_gt s 4.01 with hs4 | hs4
  · obtain ⟨_, hU_anti, _, _, _, _⟩ := riPhi_continuous_mono_and_range
    have hU3 : riPhiUpper s ≤ riPhiUpper 3 :=
      hU_anti (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) hs
    have hPhi3 : riPhiUpper 3 = riM / 3 := by unfold riPhiUpper; simp
    obtain ⟨_, hM_hi, _⟩ := riM_and_riDeltaL_bounds
    have he4 := exp_four_le_80
    have hexp_s : Real.exp (-4.01) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
    have h1 : Real.exp (4.01 : ℝ) = Real.exp 4 * Real.exp (0.01 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    have h01 : Real.exp (0.01 : ℝ) ≤ 1.02 := by
      have hb := Real.exp_bound' (x := (0.01 : ℝ)) (by norm_num) (by norm_num) (n := 2) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
      linarith
    have he401 : Real.exp (4.01 : ℝ) ≤ 82 := by
      rw [h1]
      have := (Real.exp_pos 4).le
      have := (Real.exp_pos (0.01 : ℝ)).le
      nlinarith
    have h401 : (1 / 5 : ℝ) ≤ 60 * Real.exp (-4.01) := by
      rw [Real.exp_neg, ← one_div]
      have h_inv : (1 / 82 : ℝ) ≤ 1 / Real.exp 4.01 :=
        one_div_le_one_div_of_le (Real.exp_pos 4.01) he401
      linarith
    nlinarith
  · have htail := riPhiUpper_tail_le (by linarith : 4 < s)
    nlinarith [(Real.exp_pos (-s)).le]

private lemma two_rpow_11_10_le_three : (2 : ℝ) ^ (11 / 10 : ℝ) ≤ 3 := by
  by_contra hlt
  push Not at hlt
  have h1 : (3 : ℝ) ^ 10 < ((2 : ℝ) ^ (11 / 10 : ℝ)) ^ 10 :=
    pow_lt_pow_left₀ hlt (by norm_num) (n := 10) (by decide)
  have h2 : ((2 : ℝ) ^ (11 / 10 : ℝ)) ^ (10 : ℝ) = (2 : ℝ) ^ (11 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  have h1' : (3 : ℝ) ^ (10 : ℝ) < ((2 : ℝ) ^ (11 / 10 : ℝ)) ^ (10 : ℝ) := by
    simpa [Real.rpow_natCast] using h1
  have h3 : (2 : ℝ) ^ (11 : ℝ) = (2 : ℝ) ^ (11 : ℕ) := by norm_cast
  rw [h2, h3] at h1'
  norm_num at h1'

private lemma strip_upper_partB_q_bound
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_nn : 0 ≤ C₃)
    {K₀ : ℝ} (hK₀ : 1 ≤ K₀)
    {η D : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 10) (hD : 1 ≤ D)
    {E : ℕ → ℝ} (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ z p q : ℕ} (hz₀_ge : 1000 ≤ z₀) (_hz : z₀ ≤ z)
    (hZ_log : C₃ / Real.log (z₀ : ℝ) ≤ 1 / 16)
    (hE_le : ∀ r ∈ z.primesBelow \ z₀.primesBelow, E r ≤ (r : ℝ) ^ (1 + η))
    (hpz : p < z) (hpp : p.Prime) (hz₀p : z₀ ≤ p) (hEp_cube : (E p) ^ 3 < D)
    (hqp : q < p) (hqp_p : q.Prime) (hz₀q : z₀ ≤ q)
    (hIH : ∀ w : ℕ, w < z → ∀ (D' : ℝ), 1 ≤ D' → z₀ ≤ w →
      (∀ r ∈ w.primesBelow \ z₀.primesBelow, E r ≤ D') →
      (3 ≤ σBox D' η w → deltaPlus D' η E z₀ w ≤ K₀ * uPlus (σBox D' η w)) ∧
      (1 ≤ σBox D' η w → σBox D' η w < 3 → deltaPlus D' η E z₀ w ≤ K₀ * uPlus (σBox D' η w))) :
    riBoxRoughMainUpper ((D / E p) / E q) E z₀ q / mertensRough z₀ q - 1 ≤ 8 * (4 + K₀) := by
  have hz₀2 : 2 ≤ z₀ := by omega
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hlogz₀ : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp_p.pos
  have hEp_ge : (p : ℝ) ≤ E p := hE_ge p hpp.pos
  have hEp_pos : 0 < E p := lt_of_lt_of_le hp_pos hEp_ge
  have hEp_lt_D3 : E p < D ^ (1 / 3 : ℝ) := by
    have h_eq : E p = ((E p) ^ 3) ^ (1 / 3 : ℝ) := by
      calc E p = (E p ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_mul hEp_pos.le]; norm_num
        _ = ((E p) ^ 3) ^ (1 / 3 : ℝ) := by norm_cast
    rw [h_eq]; exact Real.rpow_lt_rpow (by positivity) hEp_cube (by norm_num)
  have hp_lt_D3 : (p : ℝ) < D ^ (1 / 3 : ℝ) := lt_of_le_of_lt hEp_ge hEp_lt_D3
  have hD_gt_z03 : (z₀ : ℝ) ^ 3 < D := by
    have hz₀_le_Ep : (z₀ : ℝ) ≤ E p := (by exact_mod_cast hz₀p : (z₀ : ℝ) ≤ (p : ℝ)).trans hEp_ge
    exact lt_of_le_of_lt (pow_le_pow_left₀ hz₀_pos.le hz₀_le_Ep 3) hEp_cube
  have hD'_gt_D23 : D ^ (2 / 3 : ℝ) < D / E p := by
    rw [lt_div_iff₀ hEp_pos]
    have hpow : D ^ (2 / 3 : ℝ) * D ^ (1 / 3 : ℝ) = D := by
      rw [← Real.rpow_add (by linarith : 0 < D), show (2 / 3 + 1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
    calc D ^ (2 / 3 : ℝ) * E p
        < D ^ (2 / 3 : ℝ) * D ^ (1 / 3 : ℝ) :=
          mul_lt_mul_of_pos_left hEp_lt_D3 (Real.rpow_pos_of_pos (by linarith : 0 < D) (2 / 3 : ℝ))
      _ = D := hpow
  have hEq_ge : (q : ℝ) ≤ E q := hE_ge q hqp_p.pos
  have hEq_pos : 0 < E q := lt_of_lt_of_le hq_pos hEq_ge
  have hq_mem_z : q ∈ z.primesBelow \ z₀.primesBelow := by
    rw [Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow]
    exact ⟨⟨hqp.trans hpz, hqp_p⟩, fun h ↦ by omega⟩
  have hEq_lt : E q < D ^ ((1 + η) / 3) := by
    have h1 : (q : ℝ) ^ (1 + η) < (D ^ (1 / 3 : ℝ)) ^ (1 + η) :=
      Real.rpow_lt_rpow hq_pos.le ((by exact_mod_cast hqp : (q : ℝ) < (p : ℝ)).trans hp_lt_D3) (by linarith)
    rw [← Real.rpow_mul (by linarith), show (1 / 3 : ℝ) * (1 + η) = (1 + η) / 3 by ring] at h1
    exact (hE_le q hq_mem_z).trans_lt h1
  set D'' := (D / E p) / E q
  have hD''_gt : D ^ ((1 - η) / 3) < D'' := by
    dsimp [D'']
    rw [lt_div_iff₀ hEq_pos]
    have h1 : D ^ ((1 - η) / 3) * D ^ ((1 + η) / 3) = D ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add (by linarith : 0 < D)]; congr 1; ring
    have hmul : D ^ ((1 - η) / 3) * E q < D ^ (2 / 3 : ℝ) := by
      calc D ^ ((1 - η) / 3) * E q
          < D ^ ((1 - η) / 3) * D ^ ((1 + η) / 3) :=
            mul_lt_mul_of_pos_left hEq_lt (Real.rpow_pos_of_pos (by linarith : 0 < D) _)
        _ = D ^ (2 / 3 : ℝ) := h1
    exact hmul.trans hD'_gt_D23
  have hD''_gt_310 : D ^ (3 / 10 : ℝ) < D'' :=
    (Real.rpow_le_rpow_of_exponent_le hD (by linarith)).trans_lt hD''_gt
  have hD''_ge60 : 60 ≤ D'' := by
    have hz30 : (z₀ : ℝ) ^ (9 / 10 : ℝ) < D ^ (3 / 10 : ℝ) := by
      have h1 : ((z₀ : ℝ) ^ 3) ^ (3 / 10 : ℝ) < D ^ (3 / 10 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) hD_gt_z03 (by norm_num)
      calc (z₀ : ℝ) ^ (9 / 10 : ℝ) = ((z₀ : ℝ) ^ (3 : ℝ)) ^ (3 / 10 : ℝ) := by
            rw [← Real.rpow_mul hz₀_pos.le]; norm_num
        _ = ((z₀ : ℝ) ^ 3) ^ (3 / 10 : ℝ) := by norm_cast
        _ < D ^ (3 / 10 : ℝ) := h1
    have h60 : (60 : ℝ) ≤ (z₀ : ℝ) ^ (9 / 10 : ℝ) := by
      have h1 : (60 : ℝ) ^ (10 / 9 : ℝ) ≤ (z₀ : ℝ) := by
        have h1000 : (60 : ℝ) ^ (10 : ℝ) ≤ (1000 : ℝ) ^ (9 : ℝ) := by norm_num
        have hz1000 : (1000 : ℝ) ^ (9 : ℝ) ≤ (z₀ : ℝ) ^ (9 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hz₀_ge) (by norm_num)
        have hpow : ((60 : ℝ) ^ (10 : ℝ)) ^ (1 / 9 : ℝ) ≤ ((z₀ : ℝ) ^ (9 : ℝ)) ^ (1 / 9 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (h1000.trans hz1000) (by norm_num)
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hz₀_pos.le] at hpow
        norm_num at hpow
        exact hpow
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 9 / 10)
      rwa [← Real.rpow_mul (by norm_num), show (10 / 9 : ℝ) * (9 / 10) = 1 by norm_num, Real.rpow_one] at h2
    linarith
  have hD''_ge1 : 1 ≤ D'' := by linarith
  have hD''_nn : 0 ≤ D'' := by linarith
  rcases eq_or_lt_of_le hz₀q with hz₀q_eq | hz₀_lt_q
  · change riBoxRoughMainUpper D'' E z₀ q / mertensRough z₀ q - 1 ≤ 8 * (4 + K₀)
    rw [← hz₀q_eq]
    have hrec_q := (riBoxRough_siftedCount_bounds_and_recursion hD''_ge1 hE_ge hz₀2 le_rfl
      (fun r hr ↦ by simp at hr)).2.1
    simp only [Finset.sdiff_self, Finset.filter_empty, Finset.sum_empty, sub_zero] at hrec_q
    have hV0 : mertensRough z₀ z₀ = 1 := by simp [mertensRough]
    rw [hrec_q, hV0, div_one, sub_self]
    linarith
  set q_top := max z₀ (min q (Nat.ceil (D'' ^ (1 / 3 : ℝ))))
  have hcut_eq := riBoxRoughMainUpper_cut_tail_eq hD''_ge1 hE_ge hz₀2 hz₀_lt_q.le
  change riBoxRoughMainUpper D'' E z₀ q = riBoxRoughMainUpper D'' E z₀ q_top at hcut_eq
  rw [hcut_eq]
  rcases eq_or_lt_of_le (le_max_left z₀ (min q (Nat.ceil (D'' ^ (1 / 3 : ℝ))))) with hq_eq | hq_lt
  · have hrec0 := (riBoxRough_siftedCount_bounds_and_recursion hD''_ge1 hE_ge hz₀2 le_rfl
      (fun r hr ↦ by simp at hr)).2.1
    simp only [Finset.sdiff_self, Finset.filter_empty, Finset.sum_empty, sub_zero] at hrec0
    dsimp only [q_top]
    rw [← hq_eq, hrec0, one_div]
    have hceil_le : Nat.ceil (D'' ^ (1 / 3 : ℝ)) ≤ z₀ := by
      have : min q (Nat.ceil (D'' ^ (1 / 3 : ℝ))) ≤ z₀ :=
        (le_max_right z₀ _).trans_eq hq_eq.symm
      rcases min_choice q (Nat.ceil (D'' ^ (1 / 3 : ℝ))) with hmin | hmin
      · omega
      · rwa [hmin] at this
    have hD''_le : D'' ≤ (z₀ : ℝ) ^ 3 := by
      have h1 : D'' ^ (1 / 3 : ℝ) ≤ (z₀ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
      have h2 : (D'' ^ (1 / 3 : ℝ)) ^ 3 ≤ (z₀ : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Real.rpow_nonneg hD''_nn _) h1 3
      have h3 : (D'' ^ (1 / 3 : ℝ)) ^ 3 = D'' := by
        calc (D'' ^ (1 / 3 : ℝ)) ^ 3 = (D'' ^ (1 / 3 : ℝ)) ^ (3 : ℝ) := by norm_cast
          _ = D'' := by rw [← Real.rpow_mul hD''_nn]; norm_num
      linarith
    have hD_lt_z010 : D < (z₀ : ℝ) ^ 10 := by
      have h1 : D ^ (3 / 10 : ℝ) < (z₀ : ℝ) ^ 3 := lt_of_lt_of_le hD''_gt_310 hD''_le
      have h2 : (D ^ (3 / 10 : ℝ)) ^ (10 / 3 : ℝ) < ((z₀ : ℝ) ^ 3) ^ (10 / 3 : ℝ) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg (by linarith) _) h1 (by norm_num)
      have hl : (D ^ (3 / 10 : ℝ)) ^ (10 / 3 : ℝ) = D := by
        rw [← Real.rpow_mul (by linarith)]; norm_num
      have hr : ((z₀ : ℝ) ^ 3) ^ (10 / 3 : ℝ) = (z₀ : ℝ) ^ 10 := by
        calc ((z₀ : ℝ) ^ 3) ^ (10 / 3 : ℝ) = ((z₀ : ℝ) ^ (3 : ℝ)) ^ (10 / 3 : ℝ) := by norm_cast
          _ = (z₀ : ℝ) ^ (10 : ℝ) := by rw [← Real.rpow_mul hz₀_pos.le]; norm_num
          _ = (z₀ : ℝ) ^ 10 := by norm_cast
      linarith
    have hq_lt_z04 : (q : ℝ) < (z₀ : ℝ) ^ 4 := by
      have hq_r : (q : ℝ) < D ^ (1 / 3 : ℝ) := (by exact_mod_cast hqp : (q : ℝ) < (p : ℝ)).trans hp_lt_D3
      have h1 : D ^ (1 / 3 : ℝ) < ((z₀ : ℝ) ^ 10) ^ (1 / 3 : ℝ) :=
        Real.rpow_lt_rpow (by linarith) hD_lt_z010 (by norm_num)
      have h2 : ((z₀ : ℝ) ^ 10) ^ (1 / 3 : ℝ) ≤ (z₀ : ℝ) ^ 4 := by
        calc ((z₀ : ℝ) ^ 10) ^ (1 / 3 : ℝ)
            = ((z₀ : ℝ) ^ (10 : ℝ)) ^ (1 / 3 : ℝ) := by norm_cast
          _ = (z₀ : ℝ) ^ (10 / 3 : ℝ) := by rw [← Real.rpow_mul hz₀_pos.le]; norm_num
          _ ≤ (z₀ : ℝ) ^ (4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ z₀)) (by norm_num)
          _ = (z₀ : ℝ) ^ 4 := by norm_cast
      exact hq_r.trans (h1.trans_le h2)
    have hV_inv : (mertensRough z₀ q)⁻¹ ≤ 8 := by
      have hmr := mertensRough_cut_ratio_le hC₃ hz₀2 le_rfl hz₀_lt_q.le
      have hV0 : mertensRough z₀ z₀ = 1 := by simp [mertensRough]
      rw [hV0, one_div] at hmr
      have hlog_ratio : Real.log (q : ℝ) / Real.log (z₀ : ℝ) ≤ 4 := by
        have h1 : Real.log (q : ℝ) ≤ 4 * Real.log (z₀ : ℝ) := by
          have h2 := Real.log_le_log hq_pos hq_lt_z04.le
          rwa [Real.log_pow, Nat.cast_ofNat] at h2
        exact (div_le_iff₀ hlogz₀).mpr h1
      have hc_z0_nn : 0 ≤ C₃ / Real.log (z₀ : ℝ) := div_nonneg hC₃_nn hlogz₀.le
      have : (mertensRough z₀ q)⁻¹ ≤ 4 * (1 + 1 / 16) :=
        hmr.trans (mul_le_mul hlog_ratio (by linarith) (by linarith) (by norm_num))
      linarith
    nlinarith
  · have hq_top_le_q : q_top ≤ q := max_le hz₀_lt_q.le (min_le_left q _)
    have hq_top_lt_z : q_top < z := lt_of_le_of_lt (hq_top_le_q.trans hqp.le) hpz
    have hq_top_le_ceil : q_top ≤ Nat.ceil (D'' ^ (1 / 3 : ℝ)) := by
      dsimp [q_top] at hq_lt ⊢
      rcases max_choice z₀ (min q (Nat.ceil (D'' ^ (1 / 3 : ℝ)))) with hm | hm
      · omega
      · rw [hm]; exact min_le_right _ _
    have hq_top_pos : (0 : ℝ) < (q_top : ℝ) := by exact_mod_cast (by omega : 0 < q_top)
    have hq_top_le_2D : (q_top : ℝ) ≤ 2 * D'' ^ (1 / 3 : ℝ) := by
      have h1 : ((Nat.ceil (D'' ^ (1 / 3 : ℝ)) : ℕ) : ℝ) < D'' ^ (1 / 3 : ℝ) + 1 :=
        Nat.ceil_lt_add_one (Real.rpow_nonneg hD''_nn _)
      have h2 : (1 : ℝ) ≤ D'' ^ (1 / 3 : ℝ) := Real.one_le_rpow hD''_ge1 (by norm_num)
      have h3 : (q_top : ℝ) ≤ ((Nat.ceil (D'' ^ (1 / 3 : ℝ)) : ℕ) : ℝ) := by exact_mod_cast hq_top_le_ceil
      linarith
    have hE_r_le : ∀ r ∈ q_top.primesBelow \ z₀.primesBelow, E r ≤ D'' := by
      intro r hr
      obtain ⟨hrq, hrp⟩ := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hr).1
      have hr_lt_ceil : r < Nat.ceil (D'' ^ (1 / 3 : ℝ)) := lt_of_lt_of_le hrq hq_top_le_ceil
      have hr_le_D3 : (r : ℝ) ≤ D'' ^ (1 / 3 : ℝ) := by exact_mod_cast (Nat.lt_ceil.mp hr_lt_ceil).le
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrp.pos
      have hr_mem_z : r ∈ z.primesBelow \ z₀.primesBelow :=
        Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hq_top_lt_z.le) Subset.rfl hr
      have h1 : (r : ℝ) ^ (1 + η) ≤ (D'' ^ (1 / 3 : ℝ)) ^ (1 + η) :=
        Real.rpow_le_rpow hr_pos.le hr_le_D3 (by linarith)
      have h2 : (D'' ^ (1 / 3 : ℝ)) ^ (1 + η) = D'' ^ ((1 / 3 : ℝ) * (1 + η)) := by
        rw [← Real.rpow_mul hD''_nn]
      have h3 : D'' ^ ((1 / 3 : ℝ) * (1 + η)) ≤ D'' := by
        calc D'' ^ ((1 / 3 : ℝ) * (1 + η)) ≤ D'' ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hD''_ge1 (by linarith)
          _ = D'' := Real.rpow_one D''
      exact (hE_le r hr_mem_z).trans (h1.trans (h2.trans_le h3))
    have hσ_qtop : 1 ≤ σBox D'' η q_top := by
      unfold σBox
      have hlogq : 0 < Real.log (q_top : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q_top))
      rw [le_div_iff₀ (mul_pos (by linarith) hlogq), one_mul]
      have h_rpow : (q_top : ℝ) ^ (1 + η) ≤ D'' := by
        have h1 : (q_top : ℝ) ^ (1 + η) ≤ (2 * D'' ^ (1 / 3 : ℝ)) ^ (1 + η) :=
          Real.rpow_le_rpow hq_top_pos.le hq_top_le_2D (by linarith)
        have h2 : (2 : ℝ) ^ (1 + η) ≤ 3 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_11_10_le_three
        have h3 : (2 * D'' ^ (1 / 3 : ℝ)) ^ (1 + η) = (2 : ℝ) ^ (1 + η) * D'' ^ ((1 + η) / 3) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hD''_nn _), ← Real.rpow_mul hD''_nn]
          congr 2; ring
        have h4 : 3 ≤ D'' ^ (1 / 3 : ℝ) := by
          by_contra hlt; push Not at hlt
          have hlt3 : (D'' ^ (1 / 3 : ℝ)) ^ 3 < (3 : ℝ) ^ 3 :=
            pow_lt_pow_left₀ hlt (by positivity) (n := 3) (by decide)
          have hp3 : (D'' ^ (1 / 3 : ℝ)) ^ 3 = D'' := by
            calc (D'' ^ (1 / 3 : ℝ)) ^ 3 = (D'' ^ (1 / 3 : ℝ)) ^ (3 : ℝ) := by norm_cast
              _ = D'' := by rw [← Real.rpow_mul hD''_nn]; norm_num
          rw [hp3] at hlt3; linarith
        have h5 : 3 * D'' ^ ((1 + η) / 3) ≤ D'' ^ (1 / 3 : ℝ) * D'' ^ (11 / 30 : ℝ) :=
          mul_le_mul h4 (Real.rpow_le_rpow_of_exponent_le hD''_ge1 (by linarith)) (by positivity) (by positivity)
        have h6 : D'' ^ (1 / 3 : ℝ) * D'' ^ (11 / 30 : ℝ) ≤ D'' := by
          rw [← Real.rpow_add (by linarith : 0 < D'')]
          calc D'' ^ (1 / 3 + 11 / 30 : ℝ) ≤ D'' ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hD''_ge1 (by norm_num)
            _ = D'' := Real.rpow_one D''
        have h7 : (2 : ℝ) ^ (1 + η) * D'' ^ ((1 + η) / 3) ≤ 3 * D'' ^ ((1 + η) / 3) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        linarith
      have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos hq_top_pos _) h_rpow
      rwa [Real.log_rpow hq_top_pos] at hlog_le
    have hIH_q := hIH q_top hq_top_lt_z D'' hD''_ge1 hq_lt.le hE_r_le
    have h_delta_q : deltaPlus D'' η E z₀ q_top ≤ K₀ * uPlus (σBox D'' η q_top) := by
      rcases le_or_gt 3 (σBox D'' η q_top) with h3 | h3
      · exact hIH_q.1 h3
      · exact hIH_q.2 hσ_qtop h3
    have h_G_qtop : riBoxRoughMainUpper D'' E z₀ q_top / mertensRough z₀ q_top ≤ 4 + K₀ := by
      have hPhi := riPhiUpper_le_four hσ_qtop
      have hu := uPlus_le_three_exp_neg_three hσ_qtop
      have he3 : Real.exp (-3) ≤ 1 / 3 := by
        have h1 : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) h1
      have h_u1 : uPlus (σBox D'' η q_top) ≤ 1 := by linarith
      unfold deltaPlus at h_delta_q
      nlinarith
    have hVq_ratio : mertensRough z₀ q_top / mertensRough z₀ q ≤ 8 := by
      rcases eq_or_lt_of_le hq_top_le_q with hqt_eq | hq_top_lt_q
      · rw [hqt_eq, div_self (mertensRough_pos z₀ q).ne']; norm_num
      · have hmr := mertensRough_cut_ratio_le hC₃ hz₀2 hq_lt.le hq_top_le_q
        have hqtop_ceil : q_top = Nat.ceil (D'' ^ (1 / 3 : ℝ)) := by
          dsimp [q_top] at hq_lt hq_top_lt_q ⊢
          rcases max_choice z₀ (min q (Nat.ceil (D'' ^ (1 / 3 : ℝ)))) with hm | hm
          · omega
          · rw [hm] at hq_top_lt_q ⊢
            rcases min_choice q (Nat.ceil (D'' ^ (1 / 3 : ℝ))) with h1 | h1
            · omega
            · exact h1
        have hqtop_ge_D10 : D ^ (1 / 10 : ℝ) < (q_top : ℝ) := by
          have h1 : D ^ (1 / 10 : ℝ) < D'' ^ (1 / 3 : ℝ) := by
            have h2 : (D ^ (3 / 10 : ℝ)) ^ (1 / 3 : ℝ) < D'' ^ (1 / 3 : ℝ) :=
              Real.rpow_lt_rpow (by positivity) hD''_gt_310 (by norm_num)
            rwa [← Real.rpow_mul (by linarith), show (3 / 10 : ℝ) * (1 / 3) = 1 / 10 by norm_num] at h2
          exact h1.trans_le (by rw [hqtop_ceil]; exact Nat.le_ceil _)
        have hq_lt_D3 : (q : ℝ) < D ^ (1 / 3 : ℝ) :=
          (by exact_mod_cast hqp : (q : ℝ) < (p : ℝ)).trans hp_lt_D3
        have hlog_ratio : Real.log (q : ℝ) / Real.log (q_top : ℝ) ≤ 4 := by
          have hlogq : 0 < Real.log (q_top : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q_top))
          have hq_le_qtop4 : (q : ℝ) ≤ (q_top : ℝ) ^ (4 : ℝ) := by
            have h1 : D ^ (1 / 3 : ℝ) ≤ (D ^ (1 / 10 : ℝ)) ^ (4 : ℝ) := by
              rw [← Real.rpow_mul (by linarith)]
              exact Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
            have h2 : (D ^ (1 / 10 : ℝ)) ^ (4 : ℝ) ≤ (q_top : ℝ) ^ (4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hqtop_ge_D10.le (by norm_num)
            exact hq_lt_D3.le.trans (h1.trans h2)
          have h1 : Real.log (q : ℝ) ≤ 4 * Real.log (q_top : ℝ) := by
            have h2 := Real.log_le_log hq_pos hq_le_qtop4
            rwa [Real.log_rpow hq_top_pos] at h2
          exact (div_le_iff₀ hlogq).mpr h1
        have hc_qt : C₃ / Real.log (q_top : ℝ) ≤ 1 / 16 :=
          (div_le_div_of_nonneg_left hC₃_nn hlogz₀
            (Real.log_le_log hz₀_pos (by exact_mod_cast hq_lt.le))).trans hZ_log
        have hc_qt_nn : 0 ≤ C₃ / Real.log (q_top : ℝ) :=
          div_nonneg hC₃_nn (Real.log_pos (by exact_mod_cast (by omega : 1 < q_top))).le
        calc mertensRough z₀ q_top / mertensRough z₀ q
            ≤ (Real.log (q : ℝ) / Real.log (q_top : ℝ)) * (1 + C₃ / Real.log (q_top : ℝ)) := hmr
          _ ≤ 4 * (1 + 1 / 16) := mul_le_mul hlog_ratio (by linarith) (by linarith) (by norm_num)
          _ ≤ 8 := by norm_num
    have hVq_pos := mertensRough_pos z₀ q
    have hVqtop_pos := mertensRough_pos z₀ q_top
    have hG_nn : 0 ≤ riBoxRoughMainUpper D'' E z₀ q_top / mertensRough z₀ q_top := by
      have h1 : 0 ≤ riBoxRoughMainUpper D'' E z₀ q_top :=
        (le_trans (mertensRough_pos z₀ q_top).le
          (riBoxRough_siftedCount_bounds_and_recursion hD''_ge1 hE_ge hz₀2 hq_lt.le hE_r_le).2.2.2.2)
      exact div_nonneg h1 hVqtop_pos.le
    have h_prod : riBoxRoughMainUpper D'' E z₀ q_top / mertensRough z₀ q ≤ 8 * (4 + K₀) := by
      have heq : riBoxRoughMainUpper D'' E z₀ q_top / mertensRough z₀ q =
          (mertensRough z₀ q_top / mertensRough z₀ q) *
            (riBoxRoughMainUpper D'' E z₀ q_top / mertensRough z₀ q_top) := by
        field_simp [hVq_pos.ne', hVqtop_pos.ne']
      rw [heq]
      exact mul_le_mul hVq_ratio h_G_qtop hG_nn (by norm_num)
    linarith

private lemma strip_abel_exp_bound
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_nn : 0 ≤ C₃) {z₀ p_low : ℕ} (hz₀ : 2 ≤ z₀) (hp_low : z₀ ≤ p_low)
    (h_low_log : C₃ / Real.log (p_low : ℝ) ≤ 1 / 16)
    {L' : ℝ} (hL' : 0 < L') (ha4 : 4 ≤ L' / Real.log (p_low : ℝ)) :
    ∑ q ∈ p_low.primesBelow \ z₀.primesBelow,
        (mertensProd q / ((q : ℝ) * mertensProd p_low)) *
          Real.exp (-(L' / Real.log (q : ℝ) - 1)) ≤
      1 := by
  have hC₃_hi : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)) :=
    fun w z hw hwz ↦ (hC₃ w z hw hwz).2
  let g : ℝ → ℝ := fun t ↦ Real.exp (-(t - 1))
  set a := L' / Real.log (p_low : ℝ)
  set b := L' / Real.log (z₀ : ℝ)
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hlogz₀ : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hlog_low : 0 < Real.log (p_low : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p_low))
  have hab : a ≤ b := div_le_div_of_nonneg_left hL'.le hlogz₀
    (Real.log_le_log hz₀_pos (by exact_mod_cast hp_low))
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (Real.continuous_exp.comp (continuous_neg.comp (continuous_id.sub continuous_const))).continuousOn
  have hg_anti : AntitoneOn g (Set.Icc a b) := by
    intro x₁ _ x₂ _ hx12; exact Real.exp_le_exp.mpr (by linarith)
  have hg_nn : ∀ t ∈ Set.Icc a b, 0 ≤ g t := fun t _ ↦ (Real.exp_pos _).le
  have h_abel := abel_sdiff_antitone_upper hC₃_hi hC₃_nn hz₀ hp_low hL' hg_cont hg_anti hg_nn
  have hint1 : ∫ t in a..b, g t ≤ Real.exp (-3) := by
    have hd : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-(x - 1))) (g t) t := by
      intro t _
      have hlin : HasDerivAt (fun x : ℝ ↦ -(x - 1)) (-1) t := by
        simpa using ((hasDerivAt_id t).sub_const 1).fun_neg
      refine (hlin.exp.fun_neg).congr_deriv ?_; dsimp [g]; ring
    have hcont : Continuous g :=
      Real.continuous_exp.comp (continuous_neg.comp (continuous_id.sub continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    have hb_nn : 0 ≤ Real.exp (-(b - 1)) := (Real.exp_pos _).le
    have ha_le : Real.exp (-(a - 1)) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hint2 : ∫ t in a..b, t * g t ≤ (a + 1) * Real.exp (-3) := by
    have hd : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ ↦ -(x + 1) * Real.exp (-(x - 1))) (t * g t) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ -(x + 1)) (-1) t := by
        simpa using ((hasDerivAt_id t).add_const 1).fun_neg
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x - 1))) (-Real.exp (-(t - 1))) t := by
        have hlin : HasDerivAt (fun x : ℝ ↦ -(x - 1)) (-1) t := by
          simpa using ((hasDerivAt_id t).sub_const 1).fun_neg
        refine hlin.exp.congr_deriv ?_; ring
      refine (h1.mul h2).congr_deriv ?_; dsimp [g]; ring
    have hcont : Continuous (fun t : ℝ ↦ t * g t) :=
      continuous_id.mul (Real.continuous_exp.comp (continuous_neg.comp (continuous_id.sub continuous_const)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    have hb_nn : 0 ≤ (b + 1) * Real.exp (-(b - 1)) := mul_nonneg (by linarith) (Real.exp_pos _).le
    have ha_le : (a + 1) * Real.exp (-(a - 1)) ≤ (a + 1) * Real.exp (-3) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by linarith)
    linarith
  have he3 : Real.exp (-3) ≤ 1 := by
    rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ (by linarith [Real.add_one_le_exp (3 : ℝ)])
  have h_t1 : (1 / a) * ∫ t in a..b, g t ≤ 1 / 4 := by
    have : (1 / a) * ∫ t in a..b, g t ≤ (1 / 4) * 1 :=
      mul_le_mul (one_div_le_one_div_of_le (by norm_num) ha4) (hint1.trans he3)
        (intervalIntegral.integral_nonneg hab fun t ht ↦ hg_nn t ht) (by norm_num)
    linarith
  have h_t2 : (C₃ / Real.log (p_low : ℝ)) * g a ≤ 1 / 4 := by
    have hga : g a ≤ 1 := (Real.exp_le_exp.mpr (by linarith : -(a - 1) ≤ -3)).trans he3
    have : (C₃ / Real.log (p_low : ℝ)) * g a ≤ (1 / 16) * 1 :=
      mul_le_mul h_low_log hga (hg_nn a ⟨le_rfl, hab⟩) (by norm_num)
    linarith
  have h_t3 : (2 * C₃ / (a * L')) * ∫ t in a..b, t * g t ≤ 1 / 2 := by
    have hL'_eq : L' = a * Real.log (p_low : ℝ) := by dsimp [a]; field_simp [hlog_low.ne']
    have hcoeff : 2 * C₃ / (a * L') ≤ 2 * (1 / 16) / (a * a) := by
      rw [hL'_eq]
      have h1 : 2 * C₃ / (a * (a * Real.log (p_low : ℝ))) =
          (2 / (a * a)) * (C₃ / Real.log (p_low : ℝ)) := by ring
      have h2 : (2 / (a * a)) * (C₃ / Real.log (p_low : ℝ)) ≤ (2 / (a * a)) * (1 / 16) :=
        mul_le_mul_of_nonneg_left h_low_log (by positivity)
      have h3 : (2 / (a * a)) * (1 / 16 : ℝ) = 2 * (1 / 16) / (a * a) := by ring
      linarith
    have hint2_nn : 0 ≤ ∫ t in a..b, t * g t :=
      intervalIntegral.integral_nonneg hab fun t ht ↦ mul_nonneg (by linarith [ht.1]) (hg_nn t ht)
    have hmul : (2 * C₃ / (a * L')) * ∫ t in a..b, t * g t ≤
        (2 * (1 / 16) / (a * a)) * ((a + 1) * 1) :=
      mul_le_mul hcoeff (hint2.trans (mul_le_mul_of_nonneg_left he3 (by linarith)))
        hint2_nn (by positivity)
    have h_aa : (2 * (1 / 16) / (a * a)) * ((a + 1) * 1) ≤ 1 / 2 := by
      rw [mul_one, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    exact hmul.trans h_aa
  change ∑ q ∈ p_low.primesBelow \ z₀.primesBelow,
      (mertensProd q / ((q : ℝ) * mertensProd p_low)) * g (L' / Real.log (q : ℝ)) ≤ 1
  have h_abel' : ∑ q ∈ p_low.primesBelow \ z₀.primesBelow,
        (mertensProd q / ((q : ℝ) * mertensProd p_low)) * g (L' / Real.log (q : ℝ)) ≤
      (1 / a) * (∫ t in a..b, g t) + (C₃ / Real.log (p_low : ℝ)) * g a +
        (2 * C₃ / (a * L')) * (∫ t in a..b, t * g t) := h_abel
  linarith

private lemma strip_partA_q_bound
    {K₀ : ℝ} (hK₀ : 1 ≤ K₀)
    {η D' : ℝ} (hη : 0 < η) (hD' : 1 < D')
    {E : ℕ → ℝ} (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ z p p_low q : ℕ} (hpz : p < z) (hpp : p.Prime)
    (hp_low_le_p : p_low ≤ p) (hp_low_le_rpow : (p_low : ℝ) ≤ (p : ℝ) ^ (1 / (2 * (1 + η))))
    (hD'_gt_p2 : (p : ℝ) ^ (2 : ℝ) < D')
    (hE_le : ∀ r ∈ z.primesBelow \ z₀.primesBelow, E r ≤ (r : ℝ) ^ (1 + η))
    (hql : q < p_low) (hqp_p : q.Prime) (hz₀q : z₀ ≤ q)
    (hσ_low_ge4 : 4 ≤ (Real.log D' / (1 + η)) / Real.log (p_low : ℝ))
    (hIH : ∀ w : ℕ, w < z → ∀ (D'' : ℝ), 1 ≤ D'' → z₀ ≤ w →
      (∀ r ∈ w.primesBelow \ z₀.primesBelow, E r ≤ D'') →
      (3 ≤ σBox D'' η w → deltaPlus D'' η E z₀ w ≤ K₀ * uPlus (σBox D'' η w)) ∧
      (1 ≤ σBox D'' η w → σBox D'' η w < 3 → deltaPlus D'' η E z₀ w ≤ K₀ * uPlus (σBox D'' η w))) :
    riBoxRoughMainUpper (D' / E q) E z₀ q / mertensRough z₀ q - 1 ≤
      (60 + K₀) * Real.exp (-((Real.log D' / (1 + η)) / Real.log (q : ℝ) - 1)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp_p.pos
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hqp_p.one_lt)
  have hp_low_pos : (0 : ℝ) < (p_low : ℝ) := lt_of_lt_of_le hq_pos (by exact_mod_cast hql.le)
  have hEq_ge : (q : ℝ) ≤ E q := hE_ge q hqp_p.pos
  have hEq_pos : 0 < E q := lt_of_lt_of_le hq_pos hEq_ge
  have hq_mem_z : q ∈ z.primesBelow \ z₀.primesBelow := by
    rw [Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow]
    exact ⟨⟨hql.trans_le (hp_low_le_p.trans hpz.le), hqp_p⟩, fun h ↦ by omega⟩
  have hEq_le : E q ≤ (q : ℝ) ^ (1 + η) := hE_le q hq_mem_z
  have hpow_half : (p_low : ℝ) ^ (1 + η) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
    have h2 : (p_low : ℝ) ^ (1 + η) ≤ ((p : ℝ) ^ (1 / (2 * (1 + η)))) ^ (1 + η) :=
      Real.rpow_le_rpow hp_low_pos.le hp_low_le_rpow (by linarith)
    rw [← Real.rpow_mul hp_pos.le, show 1 / (2 * (1 + η)) * (1 + η) = 1 / 2 by
      field_simp [show (1 + η) ≠ 0 by linarith]] at h2
    exact h2
  have hEq_lt_p12 : E q < (p : ℝ) ^ (1 / 2 : ℝ) :=
    hEq_le.trans_lt ((Real.rpow_lt_rpow hq_pos.le (by exact_mod_cast hql) (by linarith)).trans_le hpow_half)
  set D'' := D' / E q
  have hD''_gt_p32 : (p : ℝ) ^ (3 / 2 : ℝ) < D'' := by
    dsimp [D'']
    rw [lt_div_iff₀ hEq_pos]
    have h1 : (p : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ (2 : ℝ) := by
      rw [← Real.rpow_add hp_pos]; norm_num
    have h2 : (p : ℝ) ^ (3 / 2 : ℝ) * E q < (p : ℝ) ^ (2 : ℝ) := by
      rw [← h1]; exact mul_lt_mul_of_pos_left hEq_lt_p12 (Real.rpow_pos_of_pos hp_pos (3 / 2 : ℝ))
    exact h2.trans hD'_gt_p2
  have hD''_ge1 : 1 ≤ D'' := by
    have : (1 : ℝ) ≤ (p : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast hpp.pos) (by norm_num)
    linarith
  have hE_r_le : ∀ r ∈ q.primesBelow \ z₀.primesBelow, E r ≤ D'' := by
    intro r hr
    obtain ⟨hrq, hrp⟩ := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hr).1
    have hr_mem_z : r ∈ z.primesBelow \ z₀.primesBelow :=
      Finset.sdiff_subset_sdiff (Nat.primesBelow_mono (hql.le.trans (hp_low_le_p.trans hpz.le))) Subset.rfl hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrp.pos
    have hr_lt_low : (r : ℝ) < (p_low : ℝ) := by exact_mod_cast hrq.trans hql
    have hEr_lt : E r < (p : ℝ) ^ (1 / 2 : ℝ) :=
      (hE_le r hr_mem_z).trans_lt ((Real.rpow_lt_rpow hr_pos.le hr_lt_low (by linarith)).trans_le hpow_half)
    have hp_12_32 : (p : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpp.pos) (by norm_num)
    exact (hEr_lt.le.trans hp_12_32).trans hD''_gt_p32.le
  set L' := Real.log D' / (1 + η)
  have hL'_pos : 0 < L' := div_pos (Real.log_pos hD') (by linarith)
  have hσ_step : L' / Real.log (q : ℝ) - 1 ≤ σBox D'' η q := by
    have h1 := σBox_step_ge (D := D') (by linarith) hη hqp_p.two_le hEq_pos hEq_le
    rwa [← div_div] at h1
  have hL'q_ge4 : 4 ≤ L' / Real.log (q : ℝ) := by
    have hlogq_le : Real.log (q : ℝ) ≤ Real.log (p_low : ℝ) :=
      Real.log_le_log hq_pos (by exact_mod_cast hql.le)
    exact hσ_low_ge4.trans (div_le_div_of_nonneg_left hL'_pos.le hlogq hlogq_le)
  have hσ''_ge3 : 3 ≤ σBox D'' η q := by linarith
  have hq_lt_z : q < z := lt_of_lt_of_le (lt_of_lt_of_le hql hp_low_le_p) hpz.le
  have hIH_q := (hIH q hq_lt_z D'' hD''_ge1 hz₀q hE_r_le).1 hσ''_ge3
  have hPhi := riPhiUpper_sub_one_le_sixty_exp hσ''_ge3
  have hu_eq : uPlus (σBox D'' η q) = Real.exp (-σBox D'' η q) := by
    unfold uPlus; simp [not_lt.mpr hσ''_ge3]
  have hexp_le : Real.exp (-σBox D'' η q) ≤ Real.exp (-(L' / Real.log (q : ℝ) - 1)) :=
    Real.exp_le_exp.mpr (by linarith)
  unfold deltaPlus at hIH_q
  rw [hu_eq] at hIH_q
  have h_delta_exp : riBoxRoughMainUpper D'' E z₀ q / mertensRough z₀ q - riPhiUpper (σBox D'' η q) ≤
      K₀ * Real.exp (-(L' / Real.log (q : ℝ) - 1)) := by
    have : K₀ * Real.exp (-σBox D'' η q) ≤ K₀ * Real.exp (-(L' / Real.log (q : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hexp_le (by linarith)
    linarith
  have h_phi_exp : riPhiUpper (σBox D'' η q) - 1 ≤ 60 * Real.exp (-(L' / Real.log (q : ℝ) - 1)) :=
    hPhi.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
  linarith

private lemma strip_one_sub_lower_div_le
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_ge1 : 1 ≤ C₃)
    {K₀ : ℝ} (hK₀ : 1 ≤ K₀)
    {η D : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 10) (hD : 1 ≤ D)
    {E : ℕ → ℝ} (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ z p : ℕ} (hz₀_ge : 1000 ≤ z₀) (hz : z₀ ≤ z)
    (hZ_log : C₃ / Real.log (z₀ : ℝ) ≤ 1 / 16)
    (hE_le : ∀ q ∈ z.primesBelow \ z₀.primesBelow, E q ≤ (q : ℝ) ^ (1 + η))
    (hp_mem : p ∈ z.primesBelow \ z₀.primesBelow)
    (hp_cube : (E p) ^ 3 < D)
    (hIH : ∀ w : ℕ, w < z → ∀ (D' : ℝ), 1 ≤ D' → z₀ ≤ w →
      (∀ r ∈ w.primesBelow \ z₀.primesBelow, E r ≤ D') →
      (3 ≤ σBox D' η w → deltaPlus D' η E z₀ w ≤ K₀ * uPlus (σBox D' η w)) ∧
      (1 ≤ σBox D' η w → σBox D' η w < 3 → deltaPlus D' η E z₀ w ≤ K₀ * uPlus (σBox D' η w))) :
    1 - riBoxRoughMainLower (D / E p) E z₀ p / mertensRough z₀ p ≤ 100 * (4 + K₀) := by
  have hz₀2 : 2 ≤ z₀ := by omega
  obtain ⟨hpz, hpp⟩ := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp_mem).1
  have hz₀p : z₀ ≤ p := by
    by_contra hlt
    exact (Finset.mem_sdiff.mp hp_mem).2 (Nat.mem_primesBelow.mpr ⟨not_le.mp hlt, hpp⟩)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hlogz₀ : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpp.one_lt)
  have hEp_ge_p : (p : ℝ) ≤ E p := hE_ge p hpp.pos
  have hEp_pos : 0 < E p := lt_of_lt_of_le hp_pos hEp_ge_p
  have hEp_ge1 : 1 ≤ E p := le_trans (by exact_mod_cast hpp.pos) hEp_ge_p
  have hEp_lt_D3 : E p < D ^ (1 / 3 : ℝ) := by
    have h_eq : E p = ((E p) ^ 3) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hEp_pos.le]; norm_num
    rw [h_eq]; exact Real.rpow_lt_rpow (by positivity) hp_cube (by norm_num)
  have hD_gt_z03 : (z₀ : ℝ) ^ 3 < D := by
    have hz₀_le_Ep : (z₀ : ℝ) ≤ E p := (by exact_mod_cast hz₀p : (z₀ : ℝ) ≤ (p : ℝ)).trans hEp_ge_p
    exact lt_of_le_of_lt (pow_le_pow_left₀ hz₀_pos.le hz₀_le_Ep 3) hp_cube
  set D' := D / E p
  have hD'_gt_D23 : D ^ (2 / 3 : ℝ) < D' := by
    dsimp [D']
    rw [lt_div_iff₀ hEp_pos]
    have hpow : D ^ (2 / 3 : ℝ) * D ^ (1 / 3 : ℝ) = D := by
      rw [← Real.rpow_add (by linarith : 0 < D), show (2 / 3 + 1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
    calc D ^ (2 / 3 : ℝ) * E p
        < D ^ (2 / 3 : ℝ) * D ^ (1 / 3 : ℝ) :=
          mul_lt_mul_of_pos_left hEp_lt_D3 (Real.rpow_pos_of_pos (by linarith : 0 < D) (2 / 3 : ℝ))
      _ = D := hpow
  have hD'_ge1 : 1 ≤ D' := by
    have : (1 : ℝ) ≤ D ^ (2 / 3 : ℝ) := Real.one_le_rpow hD (by norm_num)
    linarith
  have hp_lt_D3 : (p : ℝ) < D ^ (1 / 3 : ℝ) := lt_of_le_of_lt hEp_ge_p hEp_lt_D3
  have hp_mem_sub : p.primesBelow \ z₀.primesBelow ⊆ z.primesBelow \ z₀.primesBelow :=
    Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hpz.le) Subset.rfl
  have hpE_le : ∀ q ∈ p.primesBelow \ z₀.primesBelow, E q ≤ D' := by
    intro q hq
    have hq_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hq).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_mem.2.pos
    have hq_lt_p : (q : ℝ) < (p : ℝ) := by exact_mod_cast hq_mem.1
    have hEq_le : E q ≤ (q : ℝ) ^ (1 + η) := hE_le q (hp_mem_sub hq)
    have hEq_lt : E q < D ^ ((1 + η) / 3) := by
      have h1 : (q : ℝ) ^ (1 + η) < (D ^ (1 / 3 : ℝ)) ^ (1 + η) :=
        Real.rpow_lt_rpow hq_pos.le (hq_lt_p.trans hp_lt_D3) (by linarith)
      rw [← Real.rpow_mul (by linarith)] at h1
      have : (1 / 3 : ℝ) * (1 + η) = (1 + η) / 3 := by ring
      rw [this] at h1
      exact hEq_le.trans_lt h1
    have hD_eta_le : D ^ ((1 + η) / 3) ≤ D ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD (by linarith)
    exact (hEq_lt.trans_le hD_eta_le).le.trans hD'_gt_D23.le
  have hrec := (riBoxRough_siftedCount_bounds_and_recursion hD'_ge1 hE_ge hz₀2 hz₀p hpE_le).2.2.1
  have hsum_V := sum_mertensRough_sdiff_div_eq hz₀2 hz₀p
  have hVp_pos := mertensRough_pos z₀ p
  have h_eq_sum :
      1 - riBoxRoughMainLower D' E z₀ p / mertensRough z₀ p =
        ∑ q ∈ p.primesBelow \ z₀.primesBelow,
          (mertensRough z₀ q / ((q : ℝ) * mertensRough z₀ p)) *
            (riBoxRoughMainUpper (D' / E q) E z₀ q / mertensRough z₀ q - 1) := by
    rw [hrec]
    have hsum_eq1 :
        (∑ q ∈ p.primesBelow \ z₀.primesBelow,
            (mertensRough z₀ q / ((q : ℝ) * mertensRough z₀ p)) *
              (riBoxRoughMainUpper (D' / E q) E z₀ q / mertensRough z₀ q)) =
          (∑ q ∈ p.primesBelow \ z₀.primesBelow,
            (1 / (q : ℝ)) * riBoxRoughMainUpper (D' / E q) E z₀ q) / mertensRough z₀ p := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hVq := (mertensRough_pos z₀ q).ne'
      field_simp [hVq, hVp_pos.ne']
    have hV_sdiff := sum_mertensRough_sdiff_eq (le_refl z₀) hz₀p
    have hV0 : mertensRough z₀ z₀ = 1 := by simp [mertensRough]
    rw [hV0] at hV_sdiff
    calc 1 - (1 - ∑ q ∈ p.primesBelow \ z₀.primesBelow,
            (1 / (q : ℝ)) * riBoxRoughMainUpper (D' / E q) E z₀ q) / mertensRough z₀ p
        = (∑ q ∈ p.primesBelow \ z₀.primesBelow,
            (1 / (q : ℝ)) * riBoxRoughMainUpper (D' / E q) E z₀ q) / mertensRough z₀ p -
            (1 / mertensRough z₀ p - 1) := by ring
      _ = (∑ q ∈ p.primesBelow \ z₀.primesBelow,
            (mertensRough z₀ q / ((q : ℝ) * mertensRough z₀ p)) *
              (riBoxRoughMainUpper (D' / E q) E z₀ q / mertensRough z₀ q)) -
            (∑ q ∈ p.primesBelow \ z₀.primesBelow,
              mertensRough z₀ q / ((q : ℝ) * mertensRough z₀ p)) := by
          rw [← hsum_eq1, hV_sdiff]
      _ = ∑ q ∈ p.primesBelow \ z₀.primesBelow,
            (mertensRough z₀ q / ((q : ℝ) * mertensRough z₀ p)) *
              (riBoxRoughMainUpper (D' / E q) E z₀ q / mertensRough z₀ q - 1) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [h_eq_sum]
  set p_low := max z₀ ⌊(p : ℝ) ^ (1 / (2 * (1 + η)))⌋₊
  have hp_low_ge_z₀ : z₀ ≤ p_low := le_max_left _ _
  have hp_low_le_p : p_low ≤ p := by
    refine max_le hz₀p ?_
    have hpow_le : (p : ℝ) ^ (1 / (2 * (1 + η))) ≤ (p : ℝ) :=
      Real.rpow_le_self_of_one_le (by exact_mod_cast hpp.pos) (by
        rw [div_le_one (by linarith)]; linarith)
    exact_mod_cast (Nat.floor_le (Real.rpow_nonneg hp_pos.le _)).trans hpow_le
  have hpart : p.primesBelow \ z₀.primesBelow =
      (p_low.primesBelow \ z₀.primesBelow) ∪ (p.primesBelow \ p_low.primesBelow) := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_union, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨hqp, hqp_p⟩, hnq⟩
      by_cases hql : q < p_low
      · left; exact ⟨⟨hql, hqp_p⟩, hnq⟩
      · right; exact ⟨⟨hqp, hqp_p⟩, fun h ↦ hql h.1⟩
    · rintro (⟨⟨hql, hqp_p⟩, hnq⟩ | ⟨⟨hqp, hqp_p⟩, hnql⟩)
      · exact ⟨⟨lt_of_lt_of_le hql hp_low_le_p, hqp_p⟩, hnq⟩
      · exact ⟨⟨hqp, hqp_p⟩, fun h ↦ hnql ⟨lt_of_lt_of_le h.1 hp_low_ge_z₀, h.2⟩⟩
  have hdisj : Disjoint (p_low.primesBelow \ z₀.primesBelow) (p.primesBelow \ p_low.primesBelow) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_sdiff, Nat.mem_primesBelow] at h1 h2
    exact h2.2 h1.1
  rw [hpart, Finset.sum_union hdisj]
  -- Part A: p_low ≤ q < p
  have hV_low_p : mertensRough z₀ p_low / mertensRough z₀ p ≤ 5 := by
    have hmr := mertensRough_cut_ratio_le hC₃ hz₀2 hp_low_ge_z₀ hp_low_le_p
    have hp_low_pos : (0 : ℝ) < (p_low : ℝ) := by exact_mod_cast (by omega : 0 < p_low)
    have hlog_low_ge : Real.log (z₀ : ℝ) ≤ Real.log (p_low : ℝ) :=
      Real.log_le_log hz₀_pos (by exact_mod_cast hp_low_ge_z₀)
    have hc_low : C₃ / Real.log (p_low : ℝ) ≤ 1 / 16 :=
      (div_le_div_of_nonneg_left (by positivity) hlogz₀ hlog_low_ge).trans hZ_log
    have hlog_ratio : Real.log (p : ℝ) / Real.log (p_low : ℝ) ≤ 4 := by
      have hp_le_pow : (p : ℝ) ≤ ((p_low : ℝ) + 1) ^ (2 * (1 + η)) := by
        have h1 : (p : ℝ) ^ (1 / (2 * (1 + η))) < (p_low : ℝ) + 1 :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.add_le_add_right (le_max_right z₀ _) 1)
        have h2 : ((p : ℝ) ^ (1 / (2 * (1 + η)))) ^ (2 * (1 + η)) ≤ ((p_low : ℝ) + 1) ^ (2 * (1 + η)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hp_pos.le _) h1.le (by linarith)
        rw [← Real.rpow_mul hp_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one] at h2
        exact h2
      have hlog_p_le : Real.log (p : ℝ) ≤ 2 * (1 + η) * Real.log ((p_low : ℝ) + 1) := by
        have h1 : Real.log (p : ℝ) ≤ Real.log (((p_low : ℝ) + 1) ^ (2 * (1 + η))) :=
          Real.log_le_log hp_pos hp_le_pow
        rwa [Real.log_rpow (by linarith)] at h1
      have hlog_add : Real.log ((p_low : ℝ) + 1) ≤ Real.log (p_low : ℝ) + 1 / (p_low : ℝ) := by
        have hdiff : Real.log ((p_low : ℝ) + 1) - Real.log (p_low : ℝ) ≤ 1 / (p_low : ℝ) := by
          rw [← Real.log_div (by positivity) hp_low_pos.ne']
          have heq : ((p_low : ℝ) + 1) / (p_low : ℝ) = 1 + 1 / (p_low : ℝ) := by
            field_simp [hp_low_pos.ne']
          rw [heq]
          linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (p_low : ℝ))]
        linarith
      have hp_low_ge1000 : (1000 : ℝ) ≤ (p_low : ℝ) := by exact_mod_cast (by omega : 1000 ≤ p_low)
      have hlog_low_ge4 : 4 ≤ Real.log (p_low : ℝ) := by
        have he4 : Real.exp 4 < 1000 := by linarith [exp_four_le_80]
        calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
          _ ≤ Real.log (p_low : ℝ) := Real.log_le_log (Real.exp_pos 4) (he4.le.trans hp_low_ge1000)
      have hlog_p1_le : Real.log ((p_low : ℝ) + 1) ≤ (1 + 1 / 1000) * Real.log (p_low : ℝ) := by
        have : 1 / (p_low : ℝ) ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) hp_low_ge1000
        nlinarith
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hlog_low_ge4]
    calc mertensRough z₀ p_low / mertensRough z₀ p
        ≤ (Real.log (p : ℝ) / Real.log (p_low : ℝ)) * (1 + C₃ / Real.log (p_low : ℝ)) := hmr
      _ ≤ 4 * (1 + 1 / 16) := by gcongr
      _ ≤ 5 := by norm_num
  have hpartB :
      ∑ q ∈ p.primesBelow \ p_low.primesBelow,
          (mertensRough z₀ q / ((q : ℝ) * mertensRough z₀ p)) *
            (riBoxRoughMainUpper (D' / E q) E z₀ q / mertensRough z₀ q - 1) ≤
        32 * (4 + K₀) := by
    have h_each : ∀ q ∈ p.primesBelow \ p_low.primesBelow,
        riBoxRoughMainUpper (D' / E q) E z₀ q / mertensRough z₀ q - 1 ≤ 8 * (4 + K₀) := by
      intro q hq
      obtain ⟨hqp, hqp_p⟩ := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hq).1
      have hp_low_q : p_low ≤ q := by
        by_contra hlt; exact (Finset.mem_sdiff.mp hq).2 (Nat.mem_primesBelow.mpr ⟨not_le.mp hlt, hqp_p⟩)
      exact strip_upper_partB_q_bound hC₃ (by positivity) hK₀ hη hη_le hD hE_ge hz₀_ge hz hZ_log hE_le
        hpz hpp hz₀p hp_cube hqp hqp_p (hp_low_ge_z₀.trans hp_low_q) hIH
    have hsum_w :
        ∑ q ∈ p.primesBelow \ p_low.primesBelow,
            mertensRough z₀ q / ((q : ℝ) * mertensRough z₀ p) =
          mertensRough z₀ p_low / mertensRough z₀ p - 1 :=
      sum_mertensRough_sdiff_eq hp_low_ge_z₀ hp_low_le_p
    calc ∑ q ∈ p.primesBelow \ p_low.primesBelow,
            (mertensRough z₀ q / ((q : ℝ) * mertensRough z₀ p)) *
              (riBoxRoughMainUpper (D' / E q) E z₀ q / mertensRough z₀ q - 1)
        ≤ ∑ q ∈ p.primesBelow \ p_low.primesBelow,
            (mertensRough z₀ q / ((q : ℝ) * mertensRough z₀ p)) * (8 * (4 + K₀)) := by
          refine Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left (h_each q hq) ?_
          exact div_nonneg (mertensRough_pos z₀ q).le (mul_nonneg (by positivity) hVp_pos.le)
      _ = (mertensRough z₀ p_low / mertensRough z₀ p - 1) * (8 * (4 + K₀)) := by
          rw [← Finset.sum_mul, hsum_w]
      _ ≤ (5 - 1) * (8 * (4 + K₀)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = 32 * (4 + K₀) := by ring
  -- Part A: z₀ ≤ q < p_low
  have hpartA :
      ∑ q ∈ p_low.primesBelow \ z₀.primesBelow,
          (mertensRough z₀ q / ((q : ℝ) * mertensRough z₀ p)) *
            (riBoxRoughMainUpper (D' / E q) E z₀ q / mertensRough z₀ q - 1) ≤
        5 * (60 + K₀) := by
    rcases eq_or_lt_of_le hp_low_ge_z₀ with h_eq | h_lt
    · rw [← h_eq, Finset.sdiff_self, Finset.sum_empty]
      positivity
    · have hp_low_eq : p_low = ⌊(p : ℝ) ^ (1 / (2 * (1 + η)))⌋₊ := by
        dsimp [p_low] at h_lt ⊢
        rcases max_choice z₀ ⌊(p : ℝ) ^ (1 / (2 * (1 + η)))⌋₊ with hm | hm
        · omega
        · exact hm
      have hp_low_pos : (0 : ℝ) < (p_low : ℝ) := by exact_mod_cast (by omega : 0 < p_low)
      have hlog_low : 0 < Real.log (p_low : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p_low))
      have hp_low_le_rpow : (p_low : ℝ) ≤ (p : ℝ) ^ (1 / (2 * (1 + η))) := by
        rw [hp_low_eq]; exact Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
      have hD'_gt_p2 : (p : ℝ) ^ (2 : ℝ) < D' := by
        have h1 : (p : ℝ) ^ (2 : ℝ) < (D ^ (1 / 3 : ℝ)) ^ (2 : ℝ) :=
          Real.rpow_lt_rpow hp_pos.le hp_lt_D3 (by norm_num)
        rw [← Real.rpow_mul (by linarith), show (1 / 3 : ℝ) * 2 = 2 / 3 by ring] at h1
        exact h1.trans hD'_gt_D23
      set L' := Real.log D' / (1 + η)
      have hD'_gt1 : 1 < D' := by
        have : (1 : ℝ) ≤ (p : ℝ) ^ (2 : ℝ) := Real.one_le_rpow (by exact_mod_cast hpp.pos) (by norm_num)
        linarith
      have hL'_pos : 0 < L' := div_pos (Real.log_pos hD'_gt1) (by linarith)
      have hσ_low_ge4 : 4 ≤ L' / Real.log (p_low : ℝ) := by
        have h_pow : (p_low : ℝ) ^ (4 * (1 + η)) ≤ D' := by
          have h1 : (p_low : ℝ) ^ (4 * (1 + η)) ≤ ((p : ℝ) ^ (1 / (2 * (1 + η)))) ^ (4 * (1 + η)) :=
            Real.rpow_le_rpow hp_low_pos.le hp_low_le_rpow (by linarith)
          rw [← Real.rpow_mul hp_pos.le, show 1 / (2 * (1 + η)) * (4 * (1 + η)) = 2 by
            field_simp [show (1 + η) ≠ 0 by linarith]; ring] at h1
          exact h1.trans hD'_gt_p2.le
        have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos hp_low_pos _) h_pow
        rw [Real.log_rpow hp_low_pos] at hlog_le
        dsimp [L']
        rw [le_div_iff₀ hlog_low, le_div_iff₀ (by linarith : 0 < 1 + η)]
        linarith
      have h_each_A : ∀ q ∈ p_low.primesBelow \ z₀.primesBelow,
          riBoxRoughMainUpper (D' / E q) E z₀ q / mertensRough z₀ q - 1 ≤
            (60 + K₀) * Real.exp (-(L' / Real.log (q : ℝ) - 1)) := by
        intro q hq
        obtain ⟨hql, hqp_p⟩ := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hq).1
        have hz₀q : z₀ ≤ q := by
          by_contra hlt; exact (Finset.mem_sdiff.mp hq).2 (Nat.mem_primesBelow.mpr ⟨not_le.mp hlt, hqp_p⟩)
        exact strip_partA_q_bound hK₀ hη hD'_gt1 hE_ge hpz hpp hp_low_le_p hp_low_le_rpow hD'_gt_p2
          hE_le hql hqp_p hz₀q hσ_low_ge4 hIH
      have hc_low : C₃ / Real.log (p_low : ℝ) ≤ 1 / 16 :=
        (div_le_div_of_nonneg_left (by positivity) hlogz₀
          (Real.log_le_log hz₀_pos (by exact_mod_cast hp_low_ge_z₀))).trans hZ_log
      have h_abel_bound := strip_abel_exp_bound hC₃ (by positivity) hz₀2 hp_low_ge_z₀ hc_low hL'_pos hσ_low_ge4
      have h_sum_eq_A :
          ∑ q ∈ p_low.primesBelow \ z₀.primesBelow,
              (mertensRough z₀ q / ((q : ℝ) * mertensRough z₀ p)) *
                Real.exp (-(L' / Real.log (q : ℝ) - 1)) =
            (mertensRough z₀ p_low / mertensRough z₀ p) *
              ∑ q ∈ p_low.primesBelow \ z₀.primesBelow,
                (mertensProd q / ((q : ℝ) * mertensProd p_low)) *
                  Real.exp (-(L' / Real.log (q : ℝ) - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        obtain ⟨hql, hqp_p⟩ := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hq).1
        have hz₀q : z₀ ≤ q := by
          by_contra hlt; exact (Finset.mem_sdiff.mp hq).2 (Nat.mem_primesBelow.mpr ⟨not_le.mp hlt, hqp_p⟩)
        have hmr1 := mertensRough_ratio_eq hz₀q hql.le
        have hmr2 := mertensRough_ratio_eq hp_low_ge_z₀ hp_low_le_p
        have hV_q := (mertensRough_pos z₀ q).ne'
        have hV_low := (mertensRough_pos z₀ p_low).ne'
        have hV_p := (mertensRough_pos z₀ p).ne'
        have h_ratio_eq : mertensRough z₀ q / mertensRough z₀ p =
            (mertensRough z₀ p_low / mertensRough z₀ p) * (mertensProd q / mertensProd p_low) := by
          rw [← hmr1]
          field_simp [hV_low, hV_p, hV_q]
        calc mertensRough z₀ q / ((q : ℝ) * mertensRough z₀ p) * Real.exp (-(L' / Real.log (q : ℝ) - 1))
            = (mertensRough z₀ q / mertensRough z₀ p) / (q : ℝ) * Real.exp (-(L' / Real.log (q : ℝ) - 1)) := by ring
          _ = ((mertensRough z₀ p_low / mertensRough z₀ p) * (mertensProd q / mertensProd p_low)) / (q : ℝ) *
                Real.exp (-(L' / Real.log (q : ℝ) - 1)) := by rw [h_ratio_eq]
          _ = mertensRough z₀ p_low / mertensRough z₀ p *
                (mertensProd q / ((q : ℝ) * mertensProd p_low) * Real.exp (-(L' / Real.log (q : ℝ) - 1))) := by ring
      calc ∑ q ∈ p_low.primesBelow \ z₀.primesBelow,
              (mertensRough z₀ q / ((q : ℝ) * mertensRough z₀ p)) *
                (riBoxRoughMainUpper (D' / E q) E z₀ q / mertensRough z₀ q - 1)
          ≤ ∑ q ∈ p_low.primesBelow \ z₀.primesBelow,
              (mertensRough z₀ q / ((q : ℝ) * mertensRough z₀ p)) *
                ((60 + K₀) * Real.exp (-(L' / Real.log (q : ℝ) - 1))) := by
            refine Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left (h_each_A q hq) ?_
            exact div_nonneg (mertensRough_pos z₀ q).le (mul_nonneg (by positivity) hVp_pos.le)
        _ = (60 + K₀) * ∑ q ∈ p_low.primesBelow \ z₀.primesBelow,
              (mertensRough z₀ q / ((q : ℝ) * mertensRough z₀ p)) *
                Real.exp (-(L' / Real.log (q : ℝ) - 1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ by ring
        _ = (60 + K₀) * ((mertensRough z₀ p_low / mertensRough z₀ p) *
              ∑ q ∈ p_low.primesBelow \ z₀.primesBelow,
                (mertensProd q / ((q : ℝ) * mertensProd p_low)) *
                  Real.exp (-(L' / Real.log (q : ℝ) - 1))) := by rw [h_sum_eq_A]
        _ ≤ (60 + K₀) * (5 * 1) := by
            have hsum_nn : 0 ≤ ∑ q ∈ p_low.primesBelow \ z₀.primesBelow,
                mertensProd q / ((q : ℝ) * mertensProd p_low) * Real.exp (-(L' / Real.log (q : ℝ) - 1)) := by
              refine Finset.sum_nonneg fun q _ ↦ ?_
              exact mul_nonneg (div_nonneg (mertensProd_pos q).le
                (mul_nonneg (by positivity) (mertensProd_pos p_low).le)) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hV_low_p h_abel_bound hsum_nn (by norm_num)) (by linarith)
        _ = 5 * (60 + K₀) := by ring
  nlinarith

private lemma uMinus_sub_one_le_three_uPlus {s : ℝ} (hs : 3 ≤ s) :
    uMinus (s - 1) ≤ 3 * uPlus s := by
  unfold uMinus uPlus
  simp only [not_lt.mpr hs, ↓reduceIte]
  have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h1 : Real.exp (-(s - 1)) = Real.exp 1 * Real.exp (-s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right he1 (Real.exp_pos (-s)).le

private lemma uPlus_sub_one_le_five_uMinus {s : ℝ} (hs : 2 ≤ s) :
    uPlus (s - 1) ≤ 5 * uMinus s := by
  have he1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  rcases le_or_gt 4 s with hs4 | hs4
  · unfold uPlus uMinus
    have h3 : ¬ s - 1 < 3 := by linarith
    simp only [h3, ↓reduceIte]
    have h1 : Real.exp (-(s - 1)) = Real.exp 1 * Real.exp (-s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1]
    have hexp_nn : 0 ≤ Real.exp (-s) := (Real.exp_pos (-s)).le
    nlinarith
  · rcases lt_or_ge s 3 with hs3 | hs3
    · have hu_le : uPlus (s - 1) ≤ 3 * Real.exp (-3) := uPlus_le_three_exp_neg_three (by linarith)
      unfold uMinus
      have h1 : Real.exp (-3) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
      linarith [(Real.exp_pos (-3)).le]
    · have hu_eq : uPlus (s - 1) = (3 * Real.exp (-3)) / (s - 1) := by
        unfold uPlus
        simp only [show s - 1 < 3 by linarith, ↓reduceIte]; ring
      have hu_le : uPlus (s - 1) ≤ (3 / 2 : ℝ) * Real.exp (-3) := by
        rw [hu_eq, div_le_iff₀ (by linarith)]
        have hexp_nn : 0 ≤ Real.exp (-3) := (Real.exp_pos (-3)).le
        nlinarith
      unfold uMinus
      have h1 : Real.exp (-4) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-3) = Real.exp 1 * Real.exp (-4) := by
        rw [← Real.exp_add]; norm_num
      have h3 : (3 / 2 : ℝ) * Real.exp (-3) ≤ 5 * Real.exp (-4) := by
        rw [h2]; nlinarith [(Real.exp_pos (-4)).le]
      linarith

private lemma deltaPlus_ge_six_step
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_nn : 0 ≤ C₃) {M : ℝ} (hM : 0 ≤ M)
    {η D : ℝ} (hη : 0 < η) (hD : 1 ≤ D)
    {E : ℕ → ℝ} (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ z : ℕ} (hz₀ : 2 ≤ z₀) (hz : z₀ ≤ z)
    (hE_le : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ (p : ℝ) ^ (1 + η))
    (hE_D : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ D)
    (hσ : 6 ≤ σBox D η z)
    (h_sub : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
      deltaMinus (D / E p) η E z₀ p ≤ M * uMinus (σBox (D / E p) η p)) :
    deltaPlus D η E z₀ z ≤ (2 + M) * ((91 / 100 : ℝ) + 20 * C₃ / Real.log (z : ℝ)) * uPlus (σBox D η z) := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlogz₀ : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hD_gt_1 : 1 < D := by
    unfold σBox at hσ
    have hlogD : 6 * ((1 + η) * Real.log (z : ℝ)) ≤ Real.log D :=
      (le_div_iff₀ (mul_pos (by linarith) hlogz)).mp hσ
    have : 0 < Real.log D := by nlinarith
    by_contra h1; push Not at h1
    have := Real.log_nonpos (by linarith) h1
    linarith
  set L := Real.log D / (1 + η)
  have hL_pos : 0 < L := div_pos (Real.log_pos hD_gt_1) (by linarith)
  set σ := σBox D η z
  have hσ_eq : σ = L / Real.log (z : ℝ) := by dsimp [σ, L]; unfold σBox; field_simp
  have hall := all_cube_lt_of_sigma_ge_three hD hη hz hE_le (by linarith : 3 ≤ σBox D η z)
  have hrec := (riBoxRough_siftedCount_bounds_and_recursion hD hE_ge hz₀ hz hE_D).2.1
  rw [Finset.filter_true_of_mem hall] at hrec
  have hV_sdiff := sum_mertensRough_sdiff_eq (le_refl z₀) hz
  have hV0 : mertensRough z₀ z₀ = 1 := by simp [mertensRough]
  rw [hV0] at hV_sdiff
  have hVz := mertensRough_pos z₀ z
  have h_delta_eq :
      deltaPlus D η E z₀ z =
        (1 - riPhiUpper σ) +
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((1 - riPhiLower (σBox (D / E p) η p)) + deltaMinus (D / E p) η E z₀ p) := by
    have hsum1 :
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((1 - riPhiLower (σBox (D / E p) η p)) + deltaMinus (D / E p) η E z₀ p) =
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z)) *
              (1 - riBoxRoughMainLower (D / E p) E z₀ p / mertensRough z₀ p) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
      have hz₀p : z₀ ≤ p := by
        by_contra hlt; exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesBelow.mpr ⟨not_le.mp hlt, hp_mem.2⟩)
      have hratio : mertensProd p / ((p : ℝ) * mertensProd z) =
          mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z) := by
        calc mertensProd p / ((p : ℝ) * mertensProd z)
            = (mertensProd p / mertensProd z) / (p : ℝ) := by ring
          _ = (mertensRough z₀ p / mertensRough z₀ z) / (p : ℝ) := by
              rw [mertensRough_ratio_eq hz₀p hp_mem.1.le]
          _ = mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z) := by ring
      rw [hratio]
      unfold deltaMinus
      ring
    rw [hsum1]
    have hsum_split :
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z)) *
              (1 - riBoxRoughMainLower (D / E p) E z₀ p / mertensRough z₀ p) =
          (∑ p ∈ z.primesBelow \ z₀.primesBelow,
              mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z)) -
            (∑ p ∈ z.primesBelow \ z₀.primesBelow,
              (1 / (p : ℝ)) * riBoxRoughMainLower (D / E p) E z₀ p) / mertensRough z₀ z := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hVp := (mertensRough_pos z₀ p).ne'
      field_simp [hVp, hVz.ne']
    rw [hsum_split, hV_sdiff]
    unfold deltaPlus
    rw [hrec, sub_div]
    ring
  have h_term_le : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
      (1 - riPhiLower (σBox (D / E p) η p)) + deltaMinus (D / E p) η E z₀ p ≤
        (2 + M) * uMinus (L / Real.log (p : ℝ) - 1) := by
    intro p hp
    have hp_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.pos
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_mem.2.one_lt)
    have hEp_pos : 0 < E p := lt_of_lt_of_le hp_pos (hE_ge p hp_mem.2.pos)
    have hσ_step : L / Real.log (p : ℝ) - 1 ≤ σBox (D / E p) η p := by
      have h1 := σBox_step_ge (lt_of_lt_of_le zero_lt_one hD) hη hp_mem.2.two_le hEp_pos (hE_le p hp)
      have hL_div : L / Real.log (p : ℝ) = Real.log D / ((1 + η) * Real.log (p : ℝ)) := by
        dsimp [L]; field_simp
      linarith
    have h_Lp : 6 ≤ L / Real.log (p : ℝ) := by
      calc (6 : ℝ) ≤ σ := hσ
        _ = L / Real.log (z : ℝ) := hσ_eq
        _ ≤ L / Real.log (p : ℝ) :=
          div_le_div_of_nonneg_left hL_pos.le hlogp
            (Real.log_le_log hp_pos (by exact_mod_cast hp_mem.1.le))
    have h_σp_ge4 : 4 ≤ σBox (D / E p) η p := by linarith
    have h_phi : 1 - riPhiLower (σBox (D / E p) η p) ≤ 2 * uMinus (L / Real.log (p : ℝ) - 1) := by
      calc 1 - riPhiLower (σBox (D / E p) η p)
          ≤ 2 * Real.exp (-(σBox (D / E p) η p)) := riPhiLower_tail_le h_σp_ge4
        _ = 2 * uMinus (σBox (D / E p) η p) := rfl
        _ ≤ 2 * uMinus (L / Real.log (p : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left (uMinus_anti hσ_step) (by norm_num)
    have h_dm : deltaMinus (D / E p) η E z₀ p ≤ M * uMinus (L / Real.log (p : ℝ) - 1) :=
      calc deltaMinus (D / E p) η E z₀ p
          ≤ M * uMinus (σBox (D / E p) η p) := h_sub p hp
        _ ≤ M * uMinus (L / Real.log (p : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left (uMinus_anti hσ_step) hM
    linarith
  have h_sum_le :
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) *
            ((1 - riPhiLower (σBox (D / E p) η p)) + deltaMinus (D / E p) η E z₀ p) ≤
        (2 + M) * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * uMinus (L / Real.log (p : ℝ) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hwt_nn : 0 ≤ mertensProd p / ((p : ℝ) * mertensProd z) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2.pos
      exact div_nonneg (mertensProd_pos p).le (mul_nonneg hp_pos.le (mertensProd_pos z).le)
    calc (mertensProd p / ((p : ℝ) * mertensProd z)) *
            ((1 - riPhiLower (σBox (D / E p) η p)) + deltaMinus (D / E p) η E z₀ p)
        ≤ (mertensProd p / ((p : ℝ) * mertensProd z)) *
            ((2 + M) * uMinus (L / Real.log (p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (h_term_le p hp) hwt_nn
      _ = (2 + M) * ((mertensProd p / ((p : ℝ) * mertensProd z)) *
            uMinus (L / Real.log (p : ℝ) - 1)) := by ring
  have hC₃_hi : ∀ w z' : ℕ, 2 ≤ w → w ≤ z' →
      mertensProd w / mertensProd z' ≤
        (Real.log (z' : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)) :=
    fun w z' hw hwz ↦ (hC₃ w z' hw hwz).2
  set g : ℝ → ℝ := fun t ↦ uMinus (t - 1)
  have hg_cont : ContinuousOn g (Set.Icc (L / Real.log (z : ℝ)) (L / Real.log (z₀ : ℝ))) :=
    (uMinus_cont.comp (continuous_id.sub continuous_const)).continuousOn
  have hg_anti : AntitoneOn g (Set.Icc (L / Real.log (z : ℝ)) (L / Real.log (z₀ : ℝ))) := by
    intro a _ b _ hab
    exact uMinus_anti (by linarith)
  have hg_nn : ∀ t ∈ Set.Icc (L / Real.log (z : ℝ)) (L / Real.log (z₀ : ℝ)), 0 ≤ g t :=
    fun t _ ↦ (uMinus_pos _).le
  have h_abel := abel_sdiff_antitone_upper hC₃_hi hC₃_nn hz₀ hz hL_pos hg_cont hg_anti hg_nn
  rw [← hσ_eq] at h_abel
  have hσ_le_σ₀ : σ ≤ L / Real.log (z₀ : ℝ) := by
    rw [hσ_eq]
    exact div_le_div_of_nonneg_left hL_pos.le hlogz₀ (Real.log_le_log hz₀_pos (by exact_mod_cast hz))
  have h_int1 : (1 / σ) * (∫ t in σ..(L / Real.log (z₀ : ℝ)), g t) ≤ (91 / 100 : ℝ) * uPlus σ :=
    uMinus_contract (by linarith) hσ_le_σ₀
  have h_bd : (C₃ / Real.log (z : ℝ)) * g σ ≤ (3 * C₃ / Real.log (z : ℝ)) * uPlus σ := by
    have h1 : g σ ≤ 3 * uPlus σ := uMinus_sub_one_le_three_uPlus (by linarith)
    have h2 : 0 ≤ C₃ / Real.log (z : ℝ) := div_nonneg hC₃_nn hlogz.le
    calc (C₃ / Real.log (z : ℝ)) * g σ
        ≤ (C₃ / Real.log (z : ℝ)) * (3 * uPlus σ) := mul_le_mul_of_nonneg_left h1 h2
      _ = (3 * C₃ / Real.log (z : ℝ)) * uPlus σ := by ring
  have h_int2 :
      (2 * C₃ / (σ * L)) * (∫ t in σ..(L / Real.log (z₀ : ℝ)), t * g t) ≤
        (17 * C₃ / Real.log (z : ℝ)) * uPlus σ := by
    have hmom : ∫ t in σ..(L / Real.log (z₀ : ℝ)), t * g t ≤ 10 * σ * uPlus σ :=
      uMinus_moment_le (by linarith) hσ_le_σ₀
    have hσ_pos : 0 < σ := by linarith
    have hcoeff_nn : 0 ≤ 2 * C₃ / (σ * L) := div_nonneg (by linarith) (mul_pos hσ_pos hL_pos).le
    have h6log : 6 * Real.log (z : ℝ) ≤ L := by
      have : σ * Real.log (z : ℝ) = L := by rw [hσ_eq, div_mul_cancel₀ _ hlogz.ne']
      nlinarith
    have h_ratio : (2 * C₃ / (σ * L)) * (10 * σ) ≤ 17 * C₃ / Real.log (z : ℝ) := by
      have heq : (2 * C₃ / (σ * L)) * (10 * σ) = 20 * C₃ / L := by
        field_simp [hσ_pos.ne', hL_pos.ne']; ring
      rw [heq]
      calc 20 * C₃ / L ≤ 20 * C₃ / (6 * Real.log (z : ℝ)) :=
            div_le_div_of_nonneg_left (by linarith) (by linarith) h6log
        _ = (10 / 3 : ℝ) * C₃ / Real.log (z : ℝ) := by ring
        _ ≤ 17 * C₃ / Real.log (z : ℝ) := by
            exact div_le_div_of_nonneg_right (by linarith) hlogz.le
    calc (2 * C₃ / (σ * L)) * (∫ t in σ..(L / Real.log (z₀ : ℝ)), t * g t)
        ≤ (2 * C₃ / (σ * L)) * (10 * σ * uPlus σ) := mul_le_mul_of_nonneg_left hmom hcoeff_nn
      _ = ((2 * C₃ / (σ * L)) * (10 * σ)) * uPlus σ := by ring
      _ ≤ (17 * C₃ / Real.log (z : ℝ)) * uPlus σ :=
          mul_le_mul_of_nonneg_right h_ratio (uPlus_pos hσ_pos).le
  have h_sum_abel :
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * uMinus (L / Real.log (p : ℝ) - 1) ≤
        ((91 / 100 : ℝ) + 20 * C₃ / Real.log (z : ℝ)) * uPlus σ := by
    calc ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * g (L / Real.log (p : ℝ))
        ≤ (1 / σ) * (∫ t in σ..(L / Real.log (z₀ : ℝ)), g t) +
            (C₃ / Real.log (z : ℝ)) * g σ +
            (2 * C₃ / (σ * L)) * (∫ t in σ..(L / Real.log (z₀ : ℝ)), t * g t) := h_abel
      _ ≤ (91 / 100 : ℝ) * uPlus σ + (3 * C₃ / Real.log (z : ℝ)) * uPlus σ +
            (17 * C₃ / Real.log (z : ℝ)) * uPlus σ := by linarith
      _ = ((91 / 100 : ℝ) + 20 * C₃ / Real.log (z : ℝ)) * uPlus σ := by ring
  have h_phi_ge1 : 1 ≤ riPhiUpper σ := riPhi_continuous_mono_and_range.2.2.1 σ (by linarith)
  calc deltaPlus D η E z₀ z
      = (1 - riPhiUpper σ) +
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((1 - riPhiLower (σBox (D / E p) η p)) + deltaMinus (D / E p) η E z₀ p) := h_delta_eq
    _ ≤ 0 + (2 + M) * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * uMinus (L / Real.log (p : ℝ) - 1) := by
          linarith
    _ ≤ (2 + M) * (((91 / 100 : ℝ) + 20 * C₃ / Real.log (z : ℝ)) * uPlus σ) := by
          rw [zero_add]
          exact mul_le_mul_of_nonneg_left h_sum_abel (by linarith)
    _ = (2 + M) * ((91 / 100 : ℝ) + 20 * C₃ / Real.log (z : ℝ)) * uPlus σ := by ring

private lemma deltaMinus_ge_six_step
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_nn : 0 ≤ C₃) {M : ℝ} (hM : 0 ≤ M)
    {η D : ℝ} (hη : 0 < η) (hD : 1 ≤ D)
    {E : ℕ → ℝ} (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ z : ℕ} (hz₀ : 2 ≤ z₀) (hz : z₀ ≤ z)
    (hE_le : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ (p : ℝ) ^ (1 + η))
    (hE_D : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ D)
    (hσ : 6 ≤ σBox D η z)
    (h_sub : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
      deltaPlus (D / E p) η E z₀ p ≤ M * uPlus (σBox (D / E p) η p)) :
    deltaMinus D η E z₀ z ≤ (2 + M) * ((91 / 100 : ℝ) + 20 * C₃ / Real.log (z : ℝ)) * uMinus (σBox D η z) := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlogz₀ : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hD_gt_1 : 1 < D := by
    unfold σBox at hσ
    have hlogD : 6 * ((1 + η) * Real.log (z : ℝ)) ≤ Real.log D :=
      (le_div_iff₀ (mul_pos (by linarith) hlogz)).mp hσ
    have : 0 < Real.log D := by nlinarith
    by_contra h1; push Not at h1
    have := Real.log_nonpos (by linarith) h1
    linarith
  set L := Real.log D / (1 + η)
  have hL_pos : 0 < L := div_pos (Real.log_pos hD_gt_1) (by linarith)
  set σ := σBox D η z
  have hσ_eq : σ = L / Real.log (z : ℝ) := by dsimp [σ, L]; unfold σBox; field_simp
  have hrec := (riBoxRough_siftedCount_bounds_and_recursion hD hE_ge hz₀ hz hE_D).2.2.1
  have hV_sdiff := sum_mertensRough_sdiff_eq (le_refl z₀) hz
  have hV0 : mertensRough z₀ z₀ = 1 := by simp [mertensRough]
  rw [hV0] at hV_sdiff
  have hVz := mertensRough_pos z₀ z
  have h_delta_eq :
      deltaMinus D η E z₀ z =
        (riPhiLower σ - 1) +
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((riPhiUpper (σBox (D / E p) η p) - 1) + deltaPlus (D / E p) η E z₀ p) := by
    have hsum1 :
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((riPhiUpper (σBox (D / E p) η p) - 1) + deltaPlus (D / E p) η E z₀ p) =
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z)) *
              (riBoxRoughMainUpper (D / E p) E z₀ p / mertensRough z₀ p - 1) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
      have hz₀p : z₀ ≤ p := by
        by_contra hlt; exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesBelow.mpr ⟨not_le.mp hlt, hp_mem.2⟩)
      have hratio : mertensProd p / ((p : ℝ) * mertensProd z) =
          mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z) := by
        calc mertensProd p / ((p : ℝ) * mertensProd z)
            = (mertensProd p / mertensProd z) / (p : ℝ) := by ring
          _ = (mertensRough z₀ p / mertensRough z₀ z) / (p : ℝ) := by
              rw [mertensRough_ratio_eq hz₀p hp_mem.1.le]
          _ = mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z) := by ring
      rw [hratio]
      unfold deltaPlus
      ring
    rw [hsum1]
    have hsum_split :
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z)) *
              (riBoxRoughMainUpper (D / E p) E z₀ p / mertensRough z₀ p - 1) =
          (∑ p ∈ z.primesBelow \ z₀.primesBelow,
              (1 / (p : ℝ)) * riBoxRoughMainUpper (D / E p) E z₀ p) / mertensRough z₀ z -
            (∑ p ∈ z.primesBelow \ z₀.primesBelow,
              mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z)) := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hVp := (mertensRough_pos z₀ p).ne'
      field_simp [hVp, hVz.ne']
    rw [hsum_split, hV_sdiff]
    unfold deltaMinus
    rw [hrec, sub_div]
    ring
  have h_term_le : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
      (riPhiUpper (σBox (D / E p) η p) - 1) + deltaPlus (D / E p) η E z₀ p ≤
        (2 + M) * uPlus (L / Real.log (p : ℝ) - 1) := by
    intro p hp
    have hp_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.pos
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_mem.2.one_lt)
    have hEp_pos : 0 < E p := lt_of_lt_of_le hp_pos (hE_ge p hp_mem.2.pos)
    have hσ_step : L / Real.log (p : ℝ) - 1 ≤ σBox (D / E p) η p := by
      have h1 := σBox_step_ge (lt_of_lt_of_le zero_lt_one hD) hη hp_mem.2.two_le hEp_pos (hE_le p hp)
      have hL_div : L / Real.log (p : ℝ) = Real.log D / ((1 + η) * Real.log (p : ℝ)) := by
        dsimp [L]; field_simp
      linarith
    have h_Lp : 6 ≤ L / Real.log (p : ℝ) := by
      calc (6 : ℝ) ≤ σ := hσ
        _ = L / Real.log (z : ℝ) := hσ_eq
        _ ≤ L / Real.log (p : ℝ) :=
          div_le_div_of_nonneg_left hL_pos.le hlogp
            (Real.log_le_log hp_pos (by exact_mod_cast hp_mem.1.le))
    have h_Lp1_ge1 : 1 ≤ L / Real.log (p : ℝ) - 1 := by linarith
    have h_σp_gt4 : 4 < σBox (D / E p) η p := by linarith
    have h_σp_ge3 : 3 ≤ σBox (D / E p) η p := by linarith
    have h_phi : riPhiUpper (σBox (D / E p) η p) - 1 ≤ 2 * uPlus (L / Real.log (p : ℝ) - 1) := by
      calc riPhiUpper (σBox (D / E p) η p) - 1
          ≤ 2 * Real.exp (-(σBox (D / E p) η p)) := riPhiUpper_tail_le h_σp_gt4
        _ = 2 * uPlus (σBox (D / E p) η p) := by
            unfold uPlus; simp only [not_lt.mpr h_σp_ge3, ↓reduceIte]
        _ ≤ 2 * uPlus (L / Real.log (p : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left
              (uPlus_anti (show (1 : ℝ) ≤ L / Real.log (p : ℝ) - 1 by linarith)
                (show (1 : ℝ) ≤ σBox (D / E p) η p by linarith) hσ_step) (by norm_num)
    have h_dp : deltaPlus (D / E p) η E z₀ p ≤ M * uPlus (L / Real.log (p : ℝ) - 1) :=
      calc deltaPlus (D / E p) η E z₀ p
          ≤ M * uPlus (σBox (D / E p) η p) := h_sub p hp
        _ ≤ M * uPlus (L / Real.log (p : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left
              (uPlus_anti (show (1 : ℝ) ≤ L / Real.log (p : ℝ) - 1 by linarith)
                (show (1 : ℝ) ≤ σBox (D / E p) η p by linarith) hσ_step) hM
    linarith
  have h_sum_le :
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) *
            ((riPhiUpper (σBox (D / E p) η p) - 1) + deltaPlus (D / E p) η E z₀ p) ≤
        (2 + M) * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * uPlus (L / Real.log (p : ℝ) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hwt_nn : 0 ≤ mertensProd p / ((p : ℝ) * mertensProd z) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2.pos
      exact div_nonneg (mertensProd_pos p).le (mul_nonneg hp_pos.le (mertensProd_pos z).le)
    calc (mertensProd p / ((p : ℝ) * mertensProd z)) *
            ((riPhiUpper (σBox (D / E p) η p) - 1) + deltaPlus (D / E p) η E z₀ p)
        ≤ (mertensProd p / ((p : ℝ) * mertensProd z)) *
            ((2 + M) * uPlus (L / Real.log (p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (h_term_le p hp) hwt_nn
      _ = (2 + M) * ((mertensProd p / ((p : ℝ) * mertensProd z)) *
            uPlus (L / Real.log (p : ℝ) - 1)) := by ring
  have hC₃_hi : ∀ w z' : ℕ, 2 ≤ w → w ≤ z' →
      mertensProd w / mertensProd z' ≤
        (Real.log (z' : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)) :=
    fun w z' hw hwz ↦ (hC₃ w z' hw hwz).2
  set g : ℝ → ℝ := fun t ↦ uPlus (t - 1)
  have hg_cont : ContinuousOn g (Set.Icc (L / Real.log (z : ℝ)) (L / Real.log (z₀ : ℝ))) :=
    uPlus_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ show (1 : ℝ) ≤ t - 1 by
        have ht1 : σ ≤ t := hσ_eq.symm ▸ ht.1
        linarith
  have hg_anti : AntitoneOn g (Set.Icc (L / Real.log (z : ℝ)) (L / Real.log (z₀ : ℝ))) := by
    intro a ha b hb hab
    have ha_ge : σ ≤ a := hσ_eq.symm ▸ ha.1
    have hb_ge : σ ≤ b := hσ_eq.symm ▸ hb.1
    exact uPlus_anti (show (1 : ℝ) ≤ a - 1 by linarith)
      (show (1 : ℝ) ≤ b - 1 by linarith) (sub_le_sub_right hab 1)
  have hg_nn : ∀ t ∈ Set.Icc (L / Real.log (z : ℝ)) (L / Real.log (z₀ : ℝ)), 0 ≤ g t :=
    fun t ht ↦ (uPlus_pos (by have : σ ≤ t := hσ_eq.symm ▸ ht.1; linarith)).le
  have h_abel := abel_sdiff_antitone_upper hC₃_hi hC₃_nn hz₀ hz hL_pos hg_cont hg_anti hg_nn
  rw [← hσ_eq] at h_abel
  have hσ_le_σ₀ : σ ≤ L / Real.log (z₀ : ℝ) := by
    rw [hσ_eq]
    exact div_le_div_of_nonneg_left hL_pos.le hlogz₀ (Real.log_le_log hz₀_pos (by exact_mod_cast hz))
  have h_int1 : (1 / σ) * (∫ t in σ..(L / Real.log (z₀ : ℝ)), g t) ≤ (91 / 100 : ℝ) * uMinus σ :=
    uPlus_contract (by linarith) hσ_le_σ₀
  have h_bd : (C₃ / Real.log (z : ℝ)) * g σ ≤ (5 * C₃ / Real.log (z : ℝ)) * uMinus σ := by
    have h1 : g σ ≤ 5 * uMinus σ := uPlus_sub_one_le_five_uMinus (by linarith)
    have h2 : 0 ≤ C₃ / Real.log (z : ℝ) := div_nonneg hC₃_nn hlogz.le
    calc (C₃ / Real.log (z : ℝ)) * g σ
        ≤ (C₃ / Real.log (z : ℝ)) * (5 * uMinus σ) := mul_le_mul_of_nonneg_left h1 h2
      _ = (5 * C₃ / Real.log (z : ℝ)) * uMinus σ := by ring
  have h_int2 :
      (2 * C₃ / (σ * L)) * (∫ t in σ..(L / Real.log (z₀ : ℝ)), t * g t) ≤
        (15 * C₃ / Real.log (z : ℝ)) * uMinus σ := by
    have hmom : ∫ t in σ..(L / Real.log (z₀ : ℝ)), t * g t ≤ 30 * σ * uMinus σ :=
      uPlus_moment_le (by linarith) hσ_le_σ₀
    have hσ_pos : 0 < σ := by linarith
    have hcoeff_nn : 0 ≤ 2 * C₃ / (σ * L) := div_nonneg (by linarith) (mul_pos hσ_pos hL_pos).le
    have h6log : 6 * Real.log (z : ℝ) ≤ L := by
      have : σ * Real.log (z : ℝ) = L := by rw [hσ_eq, div_mul_cancel₀ _ hlogz.ne']
      nlinarith
    have h_ratio : (2 * C₃ / (σ * L)) * (30 * σ) ≤ 15 * C₃ / Real.log (z : ℝ) := by
      have heq : (2 * C₃ / (σ * L)) * (30 * σ) = 60 * C₃ / L := by
        field_simp [hσ_pos.ne', hL_pos.ne']; ring
      rw [heq]
      calc 60 * C₃ / L ≤ 60 * C₃ / (6 * Real.log (z : ℝ)) :=
            div_le_div_of_nonneg_left (by linarith) (by linarith) h6log
        _ = 10 * C₃ / Real.log (z : ℝ) := by ring
        _ ≤ 15 * C₃ / Real.log (z : ℝ) := div_le_div_of_nonneg_right (by linarith) hlogz.le
    calc (2 * C₃ / (σ * L)) * (∫ t in σ..(L / Real.log (z₀ : ℝ)), t * g t)
        ≤ (2 * C₃ / (σ * L)) * (30 * σ * uMinus σ) := mul_le_mul_of_nonneg_left hmom hcoeff_nn
      _ = ((2 * C₃ / (σ * L)) * (30 * σ)) * uMinus σ := by ring
      _ ≤ (15 * C₃ / Real.log (z : ℝ)) * uMinus σ :=
          mul_le_mul_of_nonneg_right h_ratio (uMinus_pos σ).le
  have h_sum_abel :
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * uPlus (L / Real.log (p : ℝ) - 1) ≤
        ((91 / 100 : ℝ) + 20 * C₃ / Real.log (z : ℝ)) * uMinus σ := by
    calc ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * g (L / Real.log (p : ℝ))
        ≤ (1 / σ) * (∫ t in σ..(L / Real.log (z₀ : ℝ)), g t) +
            (C₃ / Real.log (z : ℝ)) * g σ +
            (2 * C₃ / (σ * L)) * (∫ t in σ..(L / Real.log (z₀ : ℝ)), t * g t) := h_abel
      _ ≤ (91 / 100 : ℝ) * uMinus σ + (5 * C₃ / Real.log (z : ℝ)) * uMinus σ +
            (15 * C₃ / Real.log (z : ℝ)) * uMinus σ := by linarith
      _ = ((91 / 100 : ℝ) + 20 * C₃ / Real.log (z : ℝ)) * uMinus σ := by ring
  have h_phi_le1 : riPhiLower σ ≤ 1 := riPhi_continuous_mono_and_range.2.2.2.2.2 σ (by linarith)
  calc deltaMinus D η E z₀ z
      = (riPhiLower σ - 1) +
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((riPhiUpper (σBox (D / E p) η p) - 1) + deltaPlus (D / E p) η E z₀ p) := h_delta_eq
    _ ≤ 0 + (2 + M) * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * uPlus (L / Real.log (p : ℝ) - 1) := by
          linarith
    _ ≤ (2 + M) * (((91 / 100 : ℝ) + 20 * C₃ / Real.log (z : ℝ)) * uMinus σ) := by
          rw [zero_add]
          exact mul_le_mul_of_nonneg_left h_sum_abel (by linarith)
    _ = (2 + M) * ((91 / 100 : ℝ) + 20 * C₃ / Real.log (z : ℝ)) * uMinus σ := by ring

private lemma sigma_tail_exp_le {σ σ' : ℝ} (hσ : 2 ≤ σ) (hgap : σ + 18 ≤ σ') :
    σ' * Real.exp (-σ') ≤ (1 / 200 : ℝ) * (σ * Real.exp (-σ)) := by
  set x := σ' - σ
  have hx18 : 18 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hσ'_le : σ' ≤ σ * x := by
    have h1 : x ≤ σ * (x - 1) := by nlinarith
    have h2 : σ' = σ + x := by dsimp [x]; ring
    nlinarith
  have hpow : x ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx_pos.le 4
  have hx4 : x ^ 4 / 24 ≤ Real.exp x := by simpa [Nat.factorial] using hpow
  have hexp_inv : x * Real.exp (-x) ≤ (1 / 200 : ℝ) := by
    have h_exp_x : (200 : ℝ) * x ≤ Real.exp x := by
      have hx3 : (200 : ℝ) * 24 ≤ x ^ 3 := by
        calc (200 : ℝ) * 24 = 4800 := by norm_num
          _ ≤ 18 ^ 3 := by norm_num
          _ ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx18 3
      calc (200 : ℝ) * x ≤ (x ^ 3 / 24) * x := by nlinarith
        _ = x ^ 4 / 24 := by ring
        _ ≤ Real.exp x := hx4
    have hexp_neg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
    rw [hexp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
    linarith
  have hexp_split : Real.exp (-σ') = Real.exp (-x) * Real.exp (-σ) := by
    rw [← Real.exp_add]; congr 1; dsimp [x]; ring
  rw [hexp_split]
  calc σ' * (Real.exp (-x) * Real.exp (-σ))
      ≤ (σ * x) * (Real.exp (-x) * Real.exp (-σ)) :=
        mul_le_mul_of_nonneg_right hσ'_le (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    _ = (x * Real.exp (-x)) * (σ * Real.exp (-σ)) := by ring
    _ ≤ (1 / 200 : ℝ) * (σ * Real.exp (-σ)) :=
        mul_le_mul_of_nonneg_right hexp_inv (mul_pos (by linarith) (Real.exp_pos _)).le

private lemma cut_step_algebra
    {σ σ' q c M r S_up u δ : ℝ}
    (hσ2 : 2 ≤ σ) (hσ_le : σ ≤ σ') (hσ'hi : σ' ≤ S_up) (_hS_up : 1 ≤ S_up)
    (hc0 : 0 ≤ c) (hc16 : c ≤ 1 / 16) (hq_pos : 0 < q)
    (hq1 : σ * (1 - c) ≤ σ' * q)
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (h_comb : (σ' * q) * δ ≤ M * ((915 / 1000 : ℝ) + 18 * c) * (σ * u) +
      σ' * (2 - q) * r + 26 * (S_up + 1) ^ 2 * c) :
    δ ≤ M * ((92 / 100 : ℝ) + 30 * c) * u + 2 * S_up * r + 30 * (S_up + 1) ^ 2 * c := by
  have hσ_pos : 0 < σ := by linarith
  have h_σ'q_ge : 1 ≤ σ' * q := by nlinarith
  have hσ'q_pos : 0 < σ' * q := by linarith
  have h_inv_ratio : σ / (σ' * q) ≤ 1 + 2 * c := by
    rw [div_le_iff₀ hσ'q_pos]
    have h1mc : 1 ≤ (1 - c) * (1 + 2 * c) := by
      have : (1 - c) * (1 + 2 * c) = 1 + c * (1 - 2 * c) := by ring
      nlinarith
    calc σ ≤ σ * ((1 - c) * (1 + 2 * c)) := le_mul_of_one_le_right hσ_pos.le h1mc
      _ = (σ * (1 - c)) * (1 + 2 * c) := by ring
      _ ≤ (σ' * q) * (1 + 2 * c) := mul_le_mul_of_nonneg_right hq1 (by linarith)
      _ = (1 + 2 * c) * (σ' * q) := by ring
  have h_r_ratio : σ' * (2 - q) / (σ' * q) ≤ 2 * S_up := by
    rw [div_le_iff₀ hσ'q_pos]
    have h_2mq : σ' * (2 - q) ≤ 2 * σ' := by nlinarith
    have h_2σ'_le : 2 * σ' ≤ 2 * S_up * (σ' * q) := by nlinarith
    exact h_2mq.trans h_2σ'_le
  have h_c_ratio : 26 * (S_up + 1) ^ 2 * c / (σ' * q) ≤ 30 * (S_up + 1) ^ 2 * c := by
    rw [div_le_iff₀ hσ'q_pos]
    have h_sq_nn : 0 ≤ (S_up + 1) ^ 2 * c := mul_nonneg (sq_nonneg _) hc0
    nlinarith
  have h_M_coeff : (1 + 2 * c) * ((915 / 1000 : ℝ) + 18 * c) ≤ (92 / 100 : ℝ) + 30 * c := by
    have : c ^ 2 ≤ c / 16 := by nlinarith
    nlinarith
  have h_final_div := div_le_div_of_nonneg_right h_comb hσ'q_pos.le
  rw [mul_div_cancel_left₀ _ hσ'q_pos.ne'] at h_final_div
  have h_split :
      (M * ((915 / 1000 : ℝ) + 18 * c) * (σ * u) +
          σ' * (2 - q) * r + 26 * (S_up + 1) ^ 2 * c) / (σ' * q) =
        M * ((σ / (σ' * q)) * ((915 / 1000 : ℝ) + 18 * c)) * u +
          (σ' * (2 - q) / (σ' * q)) * r + (26 * (S_up + 1) ^ 2 * c / (σ' * q)) := by
    field_simp [hσ'q_pos.ne']
  rw [h_split] at h_final_div
  have h_m1 : M * ((σ / (σ' * q)) * ((915 / 1000 : ℝ) + 18 * c)) * u ≤
      M * ((1 + 2 * c) * ((915 / 1000 : ℝ) + 18 * c)) * u := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM) hu
    exact mul_le_mul_of_nonneg_right h_inv_ratio (by linarith)
  have h_m2 : M * ((1 + 2 * c) * ((915 / 1000 : ℝ) + 18 * c)) * u ≤
      M * ((92 / 100 : ℝ) + 30 * c) * u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_M_coeff hM) hu
  have h_r : (σ' * (2 - q) / (σ' * q)) * r ≤ 2 * S_up * r :=
    mul_le_mul_of_nonneg_right h_r_ratio hr
  linarith

private lemma cut_step_combine
    {σ σ' q c M r S_up u u' δ δ' phi_part q_part S_d S_u : ℝ}
    (hσ2 : 2 ≤ σ) (hσ_le : σ ≤ σ') (hσ'hi : σ' ≤ S_up) (hS_up : 1 ≤ S_up)
    (hc0 : 0 ≤ c) (hc16 : c ≤ 1 / 16) (hq_pos : 0 < q) (hq1 : σ * (1 - c) ≤ σ' * q)
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (h_master : (σ' * q) * δ = σ' * δ' + phi_part + q_part + σ' * S_d)
    (h_err : phi_part + q_part ≤ 26 * (S_up + 1) ^ 2 * c)
    (hδ' : δ' ≤ M * u' + r)
    (hS_d : S_d ≤ M * S_u + r * (1 - q))
    (h_u : σ' * u' + σ' * S_u ≤ ((915 / 1000 : ℝ) + 18 * c) * (σ * u)) :
    δ ≤ M * ((92 / 100 : ℝ) + 30 * c) * u + 2 * S_up * r + 30 * (S_up + 1) ^ 2 * c := by
  have hσ'_nn : 0 ≤ σ' := by linarith
  have h_M_part : σ' * δ' + σ' * S_d ≤
      M * ((915 / 1000 : ℝ) + 18 * c) * (σ * u) + σ' * (2 - q) * r := by
    have h1 := mul_le_mul_of_nonneg_left hδ' hσ'_nn
    have h2 := mul_le_mul_of_nonneg_left hS_d hσ'_nn
    have h3 := mul_le_mul_of_nonneg_left h_u hM
    have h4 : σ' * (M * u' + r) + σ' * (M * S_u + r * (1 - q)) =
        M * (σ' * u' + σ' * S_u) + σ' * (2 - q) * r := by ring
    linarith
  have h_comb :
      (σ' * q) * δ ≤ M * ((915 / 1000 : ℝ) + 18 * c) * (σ * u) +
        σ' * (2 - q) * r + 26 * (S_up + 1) ^ 2 * c := by
    linarith
  exact cut_step_algebra hσ2 hσ_le hσ'hi hS_up hc0 hc16 hq_pos hq1 hM hr hu h_comb

private lemma deltaPlus_cut_phi_err
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_nn : 0 ≤ C₃) {S_up η D : ℝ} (_hS_up : 1 ≤ S_up) (hη : 0 < η) (hD : 1 ≤ D)
    {E : ℕ → ℝ} (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ z' z : ℕ} (hz₀ : 2 ≤ z₀) (hz' : z₀ ≤ z') (hz : z' ≤ z)
    (hZ_log : C₃ / Real.log (z' : ℝ) ≤ 1 / 16)
    (hE_le : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ (p : ℝ) ^ (1 + η))
    (hσ_lo : 3 ≤ σBox D η z) (hσ'_hi : σBox D η z' ≤ S_up) (hσ'_ge20 : 20 ≤ σBox D η z') :
    let σ := σBox D η z
    let σ' := σBox D η z'
    let S_gL := ∑ p ∈ z.primesBelow \ z'.primesBelow,
      (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) * (2 - riPhiLower (σBox (D / E p) η p))
    (σ' * riPhiUpper σ' - σ * riPhiUpper σ) - 2 * (σ' - σ) + σ' * S_gL ≤
      20 * (S_up + 1) ^ 2 * (C₃ / Real.log (z' : ℝ)) := by
  intro σ σ' S_gL
  have hlogz' : 0 < Real.log (z' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z'))
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hD_gt_1 : 1 < D := by
    unfold σBox at hσ_lo
    have hlogD : 3 * ((1 + η) * Real.log (z : ℝ)) ≤ Real.log D :=
      (le_div_iff₀ (mul_pos (by linarith) hlogz)).mp hσ_lo
    have : 0 < Real.log D := by nlinarith
    by_contra h1; push Not at h1
    have := Real.log_nonpos (by linarith) h1
    linarith
  set L := Real.log D / (1 + η)
  have hL_pos : 0 < L := div_pos (Real.log_pos hD_gt_1) (by linarith)
  have hσ_eq : σ = L / Real.log (z : ℝ) := by dsimp [σ, L]; unfold σBox; field_simp
  have hσ'_eq : σ' = L / Real.log (z' : ℝ) := by dsimp [σ', L]; unfold σBox; field_simp
  have hσ_le_σ' : σ ≤ σ' := σBox_antitone_z hD hη.le (hz₀.trans hz') hz
  have hVz' := mertensRough_pos z₀ z'
  set c := C₃ / Real.log (z' : ℝ)
  have hc_nn : 0 ≤ c := div_nonneg hC₃_nn hlogz'.le
  have h_σp_ge : ∀ p ∈ z.primesBelow \ z'.primesBelow,
      L / Real.log (p : ℝ) - 1 ≤ σBox (D / E p) η p ∧ 2 ≤ L / Real.log (p : ℝ) - 1 := by
    intro p hp
    have hp_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.pos
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_mem.2.one_lt)
    have hEp_pos : 0 < E p := lt_of_lt_of_le hp_pos (hE_ge p hp_mem.2.pos)
    have h_p_in : p ∈ z.primesBelow \ z₀.primesBelow :=
      Finset.sdiff_subset_sdiff Subset.rfl (Nat.primesBelow_mono hz') hp
    have h1 := σBox_step_ge (lt_of_lt_of_le zero_lt_one hD) hη hp_mem.2.two_le hEp_pos (hE_le p h_p_in)
    have hL_div : L / Real.log (p : ℝ) = Real.log D / ((1 + η) * Real.log (p : ℝ)) := by
      dsimp [L]; field_simp
    have h2 : σ ≤ L / Real.log (p : ℝ) := by
      rw [hσ_eq]
      exact div_le_div_of_nonneg_left hL_pos.le hlogp
        (Real.log_le_log hp_pos (by exact_mod_cast hp_mem.1.le))
    refine ⟨?_, ?_⟩
    · rw [hL_div]; exact h1
    · have : 3 ≤ L / Real.log (p : ℝ) := hσ_lo.trans h2
      linarith
  set gL : ℝ → ℝ := fun t ↦ 2 - riPhiLower (t - 1)
  have hgL_cont : ContinuousOn gL (Set.Icc σ σ') :=
    continuousOn_const.sub (riPhi_continuous_mono_and_range.2.2.2.1.comp
      (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ show (2 : ℝ) ≤ t - 1 by linarith only [ht.1, show (3 : ℝ) ≤ σ from hσ_lo])
  have hgL_anti : AntitoneOn gL (Set.Icc σ σ') := by
    intro a ha b hb hab
    have hσ3 : (3 : ℝ) ≤ σ := hσ_lo
    have hmono := riPhi_continuous_mono_and_range.2.2.2.2.1
      (show (2 : ℝ) ≤ a - 1 by linarith only [ha.1, hσ3])
      (show (2 : ℝ) ≤ b - 1 by linarith only [hb.1, hσ3]) (sub_le_sub_right hab 1)
    dsimp [gL]; linarith only [hmono]
  have hgL_bounds : ∀ t ∈ Set.Icc σ σ', 1 ≤ gL t ∧ gL t ≤ 3 := by
    intro t ht
    have ht2 : 2 ≤ t - 1 := by linarith [ht.1]
    have hle1 := riPhi_continuous_mono_and_range.2.2.2.2.2 (t - 1) ht2
    have hge_neg := riPhiLower_ge_neg_one_tenth ht2
    dsimp [gL]; constructor <;> linarith
  have h_SgL_le_abel : σ' * S_gL ≤
      σ' * ∑ p ∈ z.primesBelow \ z'.primesBelow,
        (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) * gL (L / Real.log (p : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ ?_) (by linarith)
    have hwt_nn : 0 ≤ mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z') := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2.pos
      exact div_nonneg (mertensRough_pos z₀ p).le (mul_nonneg hp_pos.le hVz'.le)
    refine mul_le_mul_of_nonneg_left ?_ hwt_nn
    have hσp := h_σp_ge p hp
    have hmono := riPhi_continuous_mono_and_range.2.2.2.2.1 hσp.2 (hσp.2.trans hσp.1) hσp.1
    dsimp [gL]; linarith
  have h_abel_L := abel_mertensRough_cut_upper hC₃ hC₃_nn hz₀ hz' hz hL_pos
    (by linarith : C₃ / Real.log (z' : ℝ) ≤ 1 / 2)
    (by rw [← hσ_eq, ← hσ'_eq]; exact hgL_cont)
    (by rw [← hσ_eq, ← hσ'_eq]; exact hgL_anti)
    (by rw [← hσ_eq, ← hσ'_eq]; exact fun t ht ↦ by linarith [(hgL_bounds t ht).1])
  rw [← hσ_eq, ← hσ'_eq] at h_abel_L
  have h_gL_int_bound : ∫ t in σ..σ', gL t ≤ 3 * S_up := by
    calc ∫ t in σ..σ', gL t ≤ ∫ _t in σ..σ', (3 : ℝ) := by
          refine intervalIntegral.integral_mono_on hσ_le_σ'
            (hgL_cont.intervalIntegrable_of_Icc hσ_le_σ') intervalIntegrable_const
            fun t ht ↦ (hgL_bounds t ht).2
      _ = 3 * (σ' - σ) := by simp [mul_comm]
      _ ≤ 3 * S_up := by nlinarith only [hσ_lo, hσ_le_σ', hσ'_hi]
  have h_tgL_int_bound : ∫ t in σ..σ', t * gL t ≤ 3 * S_up ^ 2 := by
    have hcont_t : ContinuousOn (fun t ↦ t * gL t) (Set.Icc σ σ') :=
      continuousOn_id.mul hgL_cont
    calc ∫ t in σ..σ', t * gL t ≤ ∫ _t in σ..σ', (3 * S_up : ℝ) := by
          refine intervalIntegral.integral_mono_on hσ_le_σ'
            (hcont_t.intervalIntegrable_of_Icc hσ_le_σ') intervalIntegrable_const
            fun t ht ↦ ?_
          have hg3 := (hgL_bounds t ht).2
          have ht_hi : t ≤ S_up := ht.2.trans hσ'_hi
          have ht_nn : 0 ≤ t := by linarith [ht.1, show (3 : ℝ) ≤ σ from hσ_lo]
          nlinarith only [hg3, ht_hi, ht_nn, hσ_lo, hσ_le_σ', hσ'_hi]
      _ = (3 * S_up) * (σ' - σ) := by simp [mul_comm]; ring
      _ ≤ 3 * S_up ^ 2 := by nlinarith only [hσ_lo, hσ_le_σ', hσ'_hi]
  have h_phi_int := riPhi_integral_inequalities.1 σ σ' hσ_lo hσ_le_σ'
  have h_int_rewrite : ∫ t in σ..σ', riPhiLower (t - 1) = 2 * (σ' - σ) - ∫ t in σ..σ', gL t := by
    have hsub : ∫ t in σ..σ', (2 : ℝ) - gL t =
        (∫ _t in σ..σ', (2 : ℝ)) - ∫ t in σ..σ', gL t :=
      intervalIntegral.integral_sub intervalIntegrable_const (hgL_cont.intervalIntegrable_of_Icc hσ_le_σ')
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (σ' - σ) (2 : ℝ)] at hsub
    have heq : (fun t : ℝ ↦ riPhiLower (t - 1)) = (fun t : ℝ ↦ (2 : ℝ) - gL t) := by
      ext t; dsimp [gL]; ring
    rw [heq, hsub]
  have h1 : (σ' * riPhiUpper σ' - σ * riPhiUpper σ) - 2 * (σ' - σ) ≤ - ∫ t in σ..σ', gL t := by
    linarith [h_phi_int, h_int_rewrite]
  have hgL_σ : gL σ ≤ 3 := (hgL_bounds σ ⟨le_rfl, hσ_le_σ'⟩).2
  have hL_eq_σ' : L = σ' * Real.log (z' : ℝ) := by rw [hσ'_eq, div_mul_cancel₀ _ hlogz'.ne']
  have h2C₃_log : 2 * C₃ / Real.log (z' : ℝ) = 2 * c := by dsimp [c]; ring
  have h4C₃_L : 4 * C₃ / L = 4 * c / σ' := by
    rw [hL_eq_σ']; dsimp [c]; field_simp [hlogz'.ne', show σ' ≠ 0 by linarith]
  dsimp only at h_abel_L
  rw [h2C₃_log, h4C₃_L] at h_abel_L
  have h4σ' : 4 * c / σ' ≤ c := by
    have h1' : 4 * c / σ' ≤ 4 * c / 20 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hσ'_ge20
    linarith
  have hterm1 : 2 * c * ∫ t in σ..σ', gL t ≤ 6 * S_up * c := by
    have := mul_le_mul_of_nonneg_left h_gL_int_bound (by linarith : 0 ≤ 2 * c)
    linarith
  have hterm2 : 2 * c * σ * gL σ ≤ 6 * S_up * c := by
    have hsg : σ * gL σ ≤ S_up * 3 :=
      mul_le_mul (hσ_le_σ'.trans hσ'_hi) hgL_σ (by linarith only [(hgL_bounds σ ⟨le_rfl, hσ_le_σ'⟩).1])
        (by linarith only [hσ_lo, hσ_le_σ', hσ'_hi])
    nlinarith only [hc_nn, hsg]
  have hterm3 : (4 * c / σ') * ∫ t in σ..σ', t * gL t ≤ 3 * S_up ^ 2 * c := by
    have h_int_nn : 0 ≤ ∫ t in σ..σ', t * gL t := by
      refine intervalIntegral.integral_nonneg hσ_le_σ' fun t ht ↦ ?_
      exact mul_nonneg (by linarith [ht.1, show (3 : ℝ) ≤ σ from hσ_lo]) (by linarith [(hgL_bounds t ht).1])
    calc (4 * c / σ') * ∫ t in σ..σ', t * gL t
        ≤ c * ∫ t in σ..σ', t * gL t := mul_le_mul_of_nonneg_right h4σ' h_int_nn
      _ ≤ c * (3 * S_up ^ 2) := mul_le_mul_of_nonneg_left h_tgL_int_bound hc_nn
      _ = 3 * S_up ^ 2 * c := by ring
  calc (σ' * riPhiUpper σ' - σ * riPhiUpper σ) - 2 * (σ' - σ) + σ' * S_gL
      ≤ (σ' * S_gL - ∫ t in σ..σ', gL t) := by linarith only [h1]
    _ ≤ 2 * c * (∫ t in σ..σ', gL t) + (2 * c * σ) * gL σ + (4 * c / σ') * ∫ t in σ..σ', t * gL t := by
        linarith only [h_SgL_le_abel, h_abel_L]
    _ ≤ 6 * S_up * c + 6 * S_up * c + 3 * S_up ^ 2 * c := by linarith only [hterm1, hterm2, hterm3]
    _ ≤ 20 * (S_up + 1) ^ 2 * c := by nlinarith only [hc_nn, hσ_lo, hσ_le_σ', hσ'_hi]

private lemma deltaPlus_cut_uM_main
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_nn : 0 ≤ C₃) {η D : ℝ} (hη : 0 < η) (hD : 1 ≤ D)
    {z₀ z' z : ℕ} (hz₀ : 2 ≤ z₀) (hz' : z₀ ≤ z') (hz : z' ≤ z)
    (hZ_log : C₃ / Real.log (z' : ℝ) ≤ 1 / 16)
    (hσ_lo : 3 ≤ σBox D η z) (hσ_gap : σBox D η z + 18 ≤ σBox D η z') (hσ'_ge20 : 20 ≤ σBox D η z') :
    let L := Real.log D / (1 + η)
    let σ := σBox D η z
    let σ' := σBox D η z'
    let c := C₃ / Real.log (z' : ℝ)
    let S_um := ∑ p ∈ z.primesBelow \ z'.primesBelow,
      (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) * uMinus (L / Real.log (p : ℝ) - 1)
    σ' * uPlus σ' + σ' * S_um ≤ ((915 / 1000 : ℝ) + 18 * c) * (σ * uPlus σ) := by
  intro L σ σ' c S_um
  have hlogz' : 0 < Real.log (z' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z'))
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hD_gt_1 : 1 < D := by
    unfold σBox at hσ_lo
    have hlogD : 3 * ((1 + η) * Real.log (z : ℝ)) ≤ Real.log D :=
      (le_div_iff₀ (mul_pos (by linarith) hlogz)).mp hσ_lo
    have : 0 < Real.log D := by nlinarith
    by_contra h1; push Not at h1
    have := Real.log_nonpos (by linarith) h1
    linarith
  have hL_pos : 0 < L := div_pos (Real.log_pos hD_gt_1) (by linarith)
  have hσ_eq : σ = L / Real.log (z : ℝ) := by dsimp [σ, L]; unfold σBox; field_simp
  have hσ'_eq : σ' = L / Real.log (z' : ℝ) := by dsimp [σ', L]; unfold σBox; field_simp
  have hσ_le_σ' : σ ≤ σ' := σBox_antitone_z hD hη.le (hz₀.trans hz') hz
  have hc_nn : 0 ≤ c := div_nonneg hC₃_nn hlogz'.le
  set gU : ℝ → ℝ := fun t ↦ uMinus (t - 1)
  have hgU_cont : ContinuousOn gU (Set.Icc σ σ') :=
    (uMinus_cont.comp (continuous_id.sub continuous_const)).continuousOn
  have hgU_anti : AntitoneOn gU (Set.Icc σ σ') := fun _ _ _ _ hab ↦ uMinus_anti (by linarith)
  have hgU_nn : ∀ t ∈ Set.Icc σ σ', 0 ≤ gU t := fun t _ ↦ (uMinus_pos _).le
  have h_abel_U := abel_mertensRough_cut_upper hC₃ hC₃_nn hz₀ hz' hz hL_pos
    (by linarith : C₃ / Real.log (z' : ℝ) ≤ 1 / 2)
    (by rw [← hσ_eq, ← hσ'_eq]; exact hgU_cont)
    (by rw [← hσ_eq, ← hσ'_eq]; exact hgU_anti)
    (by rw [← hσ_eq, ← hσ'_eq]; exact hgU_nn)
  dsimp only at h_abel_U
  rw [← hσ_eq, ← hσ'_eq] at h_abel_U
  have hS_um_eq : S_um = ∑ p ∈ z.primesBelow \ z'.primesBelow,
      (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) * gU (L / Real.log (p : ℝ)) := rfl
  rw [← hS_um_eq] at h_abel_U
  have hu_pos : 0 < uPlus σ := uPlus_pos (by linarith)
  have h1 : σ' * uPlus σ' ≤ (1 / 200 : ℝ) * (σ * uPlus σ) := by
    have h_σ'3 : ¬ σ' < 3 := by linarith
    have h_σ3 : ¬ σ < 3 := by linarith
    unfold uPlus
    simp only [h_σ'3, h_σ3, ↓reduceIte]
    exact sigma_tail_exp_le (by linarith) hσ_gap
  have h2 : ∫ t in σ..σ', gU t ≤ (91 / 100 : ℝ) * (σ * uPlus σ) := by
    have hc1 := uMinus_contract (by linarith : 3 ≤ σ) hσ_le_σ'
    have hmul := mul_le_mul_of_nonneg_left hc1 (by linarith : 0 ≤ σ)
    have hσ_ne : σ ≠ 0 := by linarith
    have hcancel : σ * ((1 / σ) * ∫ t in σ..σ', gU t) = ∫ t in σ..σ', gU t := by
      change σ * ((1 / σ) * ∫ t in σ..σ', uMinus (t - 1)) = _
      field_simp [hσ_ne]; rfl
    linarith only [hmul, hcancel]
  have h3 : gU σ ≤ 3 * uPlus σ := uMinus_sub_one_le_three_uPlus (by linarith)
  have h4 : ∫ t in σ..σ', t * gU t ≤ 10 * (σ * uPlus σ) := by
    simpa [gU, mul_assoc] using uMinus_moment_le (by linarith : 3 ≤ σ) hσ_le_σ'
  have hL_eq_σ' : L = σ' * Real.log (z' : ℝ) := by rw [hσ'_eq, div_mul_cancel₀ _ hlogz'.ne']
  have h2C₃_log : 2 * C₃ / Real.log (z' : ℝ) = 2 * c := by dsimp [c]; ring
  have h4C₃_L : 4 * C₃ / L = 4 * c / σ' := by
    rw [hL_eq_σ']; dsimp [c]; field_simp [hlogz'.ne', show σ' ≠ 0 by linarith]
  rw [h2C₃_log, h4C₃_L] at h_abel_U
  have h4σ' : 4 * c / σ' ≤ c / 5 := by
    have : 4 * c / σ' ≤ 4 * c / 20 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hσ'_ge20
    linarith
  have h_int_nn : 0 ≤ ∫ t in σ..σ', t * gU t :=
    intervalIntegral.integral_nonneg hσ_le_σ' fun t ht ↦ mul_nonneg (by linarith [ht.1]) (uMinus_pos _).le
  have h5 : (4 * c / σ') * ∫ t in σ..σ', t * gU t ≤ 2 * c * (σ * uPlus σ) := by
    calc (4 * c / σ') * ∫ t in σ..σ', t * gU t
        ≤ (c / 5) * ∫ t in σ..σ', t * gU t := mul_le_mul_of_nonneg_right h4σ' h_int_nn
      _ ≤ (c / 5) * (10 * (σ * uPlus σ)) := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = 2 * c * (σ * uPlus σ) := by ring
  have h6 : (1 + 2 * c) * ∫ t in σ..σ', gU t ≤ (1 + 2 * c) * ((91 / 100 : ℝ) * (σ * uPlus σ)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h7 : (2 * c * σ) * gU σ ≤ 6 * c * (σ * uPlus σ) := by
    have h3σ : σ * gU σ ≤ σ * (3 * uPlus σ) :=
      mul_le_mul_of_nonneg_left h3 (by linarith only [hσ_lo])
    nlinarith only [hc_nn, h3σ]
  have h8 : (1 + 2 * c) * (91 / 100 : ℝ) + 6 * c + 2 * c + 1 / 200 ≤ 915 / 1000 + 18 * c := by
    linarith
  have h9 : ((1 + 2 * c) * (91 / 100 : ℝ) + 6 * c + 2 * c + 1 / 200) * (σ * uPlus σ) ≤
      (915 / 1000 + 18 * c) * (σ * uPlus σ) :=
    mul_le_mul_of_nonneg_right h8 (mul_pos (by linarith only [hσ_lo]) hu_pos).le
  have h10 : (1 / 200 : ℝ) * (σ * uPlus σ) +
      ((1 + 2 * c) * (∫ t in σ..σ', gU t) + (2 * c * σ) * gU σ +
        (4 * c / σ') * (∫ t in σ..σ', t * gU t)) ≤
      (915 / 1000 + 18 * c) * (σ * uPlus σ) := by
    have hsum := add_le_add (add_le_add (add_le_add (le_refl ((1 / 200 : ℝ) * (σ * uPlus σ))) h6) h7) h5
    refine le_trans (le_of_eq_of_le (by ring) hsum) (le_trans (le_of_eq (by ring)) h9)
  exact le_trans (add_le_add h1 h_abel_U) h10

private lemma deltaPlus_cut_step
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_ge1 : 1 ≤ C₃) {M r S_up : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r) (hS_up : 1 ≤ S_up)
    {η D : ℝ} (hη : 0 < η) (hD : 1 ≤ D)
    {E : ℕ → ℝ} (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ z' z : ℕ} (hz₀ : 2 ≤ z₀) (hz' : z₀ ≤ z') (hz'_ge3 : 3 ≤ z') (hz : z' ≤ z)
    (hZ_log : C₃ / Real.log (z' : ℝ) ≤ 1 / 16)
    (hE_le : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ (p : ℝ) ^ (1 + η))
    (hE_D : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ D)
    (hσ_lo : 3 ≤ σBox D η z) (hσ_gap : σBox D η z + 18 ≤ σBox D η z') (hσ'_hi : σBox D η z' ≤ S_up)
    (hz'_hi : deltaPlus D η E z₀ z' ≤ M * uPlus (σBox D η z') + r)
    (h_tail : ∀ p ∈ z.primesBelow \ z'.primesBelow,
      deltaMinus (D / E p) η E z₀ p ≤ M * uMinus (σBox (D / E p) η p) + r) :
    deltaPlus D η E z₀ z ≤
      M * ((92 / 100 : ℝ) + 30 * C₃ / Real.log (z' : ℝ)) * uPlus (σBox D η z) +
        2 * S_up * r + 30 * (S_up + 1) ^ 2 * (C₃ / Real.log (z' : ℝ)) := by
  have hC₃_nn : 0 ≤ C₃ := by linarith
  have hz'2 : 2 ≤ z' := hz₀.trans hz'
  have hz'_pos : (0 : ℝ) < (z' : ℝ) := by exact_mod_cast (by omega : 0 < z')
  have hlogz' : 0 < Real.log (z' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z'))
  have hlogz'_ge1 : 1 ≤ Real.log (z' : ℝ) := by
    have h1 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
    have h2 : Real.log 3 ≤ Real.log (z' : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hz'_ge3)
    linarith
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hD_gt_1 : 1 < D := by
    unfold σBox at hσ_lo
    have hlogD : 3 * ((1 + η) * Real.log (z : ℝ)) ≤ Real.log D :=
      (le_div_iff₀ (mul_pos (by linarith) hlogz)).mp hσ_lo
    have : 0 < Real.log D := by nlinarith
    by_contra h1; push Not at h1
    have := Real.log_nonpos (by linarith) h1
    linarith
  set L := Real.log D / (1 + η)
  have hL_pos : 0 < L := div_pos (Real.log_pos hD_gt_1) (by linarith)
  set σ := σBox D η z
  set σ' := σBox D η z'
  have hσ_eq : σ = L / Real.log (z : ℝ) := by dsimp [σ, L]; unfold σBox; field_simp
  have hσ'_eq : σ' = L / Real.log (z' : ℝ) := by dsimp [σ', L]; unfold σBox; field_simp
  have hσ_le_σ' : σ ≤ σ' := σBox_antitone_z hD hη.le hz'2 hz
  have hall_z := all_cube_lt_of_sigma_ge_three hD hη (hz'.trans hz) hE_le hσ_lo
  have hall_z' : ∀ p ∈ z'.primesBelow \ z₀.primesBelow, (E p) ^ 3 < D :=
    fun p hp ↦ hall_z p (Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hz) Subset.rfl hp)
  have hcut := riBoxRoughMainUpper_cut hD hE_ge hz₀ hz' hz hE_D hall_z'
  have hfilt : (z.primesBelow \ z'.primesBelow).filter (fun p ↦ (E p) ^ 3 < D) =
      z.primesBelow \ z'.primesBelow := by
    refine Finset.filter_true_of_mem fun p hp ↦ hall_z p ?_
    exact Finset.sdiff_subset_sdiff Subset.rfl (Nat.primesBelow_mono hz') hp
  rw [hfilt] at hcut
  set q := mertensRough z₀ z / mertensRough z₀ z'
  have hVz := mertensRough_pos z₀ z
  have hVz' := mertensRough_pos z₀ z'
  have hq_pos : 0 < q := div_pos hVz hVz'
  set c := C₃ / Real.log (z' : ℝ)
  have hc_nn : 0 ≤ c := div_nonneg hC₃_nn hlogz'.le
  have hq_raw := sigma_mertensRatio_diff hC₃ hC₃_nn hz₀ hz' hz hL_pos (by linarith : C₃ / Real.log (z' : ℝ) ≤ 1 / 2)
  dsimp only at hq_raw
  rw [← hσ_eq, ← hσ'_eq] at hq_raw
  have hq1 : σ * (1 - c) ≤ σ' * q := hq_raw.1
  have hq3 : |σ' * q - σ| ≤ 2 * c * σ := by simpa [c, q, mul_div_assoc] using hq_raw.2.2
  have hσ'q_pos : 0 < σ' * q :=
    lt_of_lt_of_le (mul_pos (by linarith only [hσ_lo]) (by linarith only [hZ_log])) hq1
  have h_sum_wt : ∑ p ∈ z.primesBelow \ z'.primesBelow,
      mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z') = 1 - q :=
    sum_mertensRough_sdiff_div_eq hz' hz
  set S_gL := ∑ p ∈ z.primesBelow \ z'.primesBelow,
      (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) * (2 - riPhiLower (σBox (D / E p) η p))
  set S_dm := ∑ p ∈ z.primesBelow \ z'.primesBelow,
      (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) * deltaMinus (D / E p) η E z₀ p
  have h_master :
      (σ' * q) * deltaPlus D η E z₀ z =
        σ' * deltaPlus D η E z₀ z' +
          ((σ' * riPhiUpper σ' - σ * riPhiUpper σ) - 2 * (σ' - σ) + σ' * S_gL) +
          (σ - σ' * q) * (riPhiUpper σ - 2) +
          σ' * S_dm := by
    have h_div :
        q * (riPhiUpper σ + deltaPlus D η E z₀ z) =
          (riPhiUpper σ' + deltaPlus D η E z₀ z') + (S_gL - 2 * (1 - q)) + S_dm := by
      have hLHS : q * (riPhiUpper σ + deltaPlus D η E z₀ z) =
          riBoxRoughMainUpper D E z₀ z / mertensRough z₀ z' := by
        dsimp [q]; unfold deltaPlus; field_simp [hVz.ne', hVz'.ne']; ring
      have hRHS_z' : riPhiUpper σ' + deltaPlus D η E z₀ z' =
          riBoxRoughMainUpper D E z₀ z' / mertensRough z₀ z' := by
        unfold deltaPlus; ring
      have hRHS_sum : (S_gL - 2 * (1 - q)) + S_dm =
          - (∑ p ∈ z.primesBelow \ z'.primesBelow,
              (1 / (p : ℝ)) * riBoxRoughMainLower (D / E p) E z₀ p) / mertensRough z₀ z' := by
        have h2q : 2 * (1 - q) = ∑ p ∈ z.primesBelow \ z'.primesBelow,
            2 * (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) := by
          rw [← Finset.mul_sum, h_sum_wt]
        rw [h2q]
        dsimp only [S_gL, S_dm]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hVp := (mertensRough_pos z₀ p).ne'
        unfold deltaMinus
        field_simp [hVp, hVz'.ne']
        ring
      rw [hLHS, hRHS_z', add_assoc _ (S_gL - 2 * (1 - q)) S_dm, hRHS_sum, hcut, sub_div]; ring
    have hmul := congrArg (fun x : ℝ ↦ σ' * x) h_div
    calc (σ' * q) * deltaPlus D η E z₀ z
        = σ' * (q * (riPhiUpper σ + deltaPlus D η E z₀ z)) - σ' * q * riPhiUpper σ := by ring
      _ = σ' * ((riPhiUpper σ' + deltaPlus D η E z₀ z') + (S_gL - 2 * (1 - q)) + S_dm) -
            σ' * q * riPhiUpper σ := by rw [hmul]
      _ = σ' * deltaPlus D η E z₀ z' +
            ((σ' * riPhiUpper σ' - σ * riPhiUpper σ) - 2 * (σ' - σ) + σ' * S_gL) +
            (σ - σ' * q) * (riPhiUpper σ - 2) + σ' * S_dm := by ring
  have hσ'_ge20 : 20 ≤ σ' := by linarith
  have h_phi_err :
      (σ' * riPhiUpper σ' - σ * riPhiUpper σ) - 2 * (σ' - σ) + σ' * S_gL ≤
        20 * (S_up + 1) ^ 2 * c :=
    deltaPlus_cut_phi_err hC₃ hC₃_nn hS_up hη hD hE_ge hz₀ hz' hz hZ_log hE_le hσ_lo hσ'_hi hσ'_ge20
  have h_σp_ge : ∀ p ∈ z.primesBelow \ z'.primesBelow,
      L / Real.log (p : ℝ) - 1 ≤ σBox (D / E p) η p ∧ 2 ≤ L / Real.log (p : ℝ) - 1 := by
    intro p hp
    have hp_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.pos
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_mem.2.one_lt)
    have hEp_pos : 0 < E p := lt_of_lt_of_le hp_pos (hE_ge p hp_mem.2.pos)
    have h_p_in : p ∈ z.primesBelow \ z₀.primesBelow :=
      Finset.sdiff_subset_sdiff Subset.rfl (Nat.primesBelow_mono hz') hp
    have h1 := σBox_step_ge (lt_of_lt_of_le zero_lt_one hD) hη hp_mem.2.two_le hEp_pos (hE_le p h_p_in)
    have hL_div : L / Real.log (p : ℝ) = Real.log D / ((1 + η) * Real.log (p : ℝ)) := by
      dsimp [L]; field_simp
    have h2 : σ ≤ L / Real.log (p : ℝ) := by
      rw [hσ_eq]
      exact div_le_div_of_nonneg_left hL_pos.le hlogp
        (Real.log_le_log hp_pos (by exact_mod_cast hp_mem.1.le))
    refine ⟨?_, ?_⟩
    · rw [hL_div]; exact h1
    · have : 3 ≤ L / Real.log (p : ℝ) := hσ_lo.trans h2
      linarith
  have h_q_err : (σ - σ' * q) * (riPhiUpper σ - 2) ≤ 4 * S_up * c := by
    have h1 : 1 ≤ riPhiUpper σ := riPhi_continuous_mono_and_range.2.2.1 σ (by linarith)
    have h4 : riPhiUpper σ ≤ 4 := riPhiUpper_le_four (by linarith)
    have habs_phi : |riPhiUpper σ - 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmul := mul_le_mul hq3 habs_phi (abs_nonneg _) (mul_nonneg (by linarith) (by linarith))
    have heq : |(σ - σ' * q) * (riPhiUpper σ - 2)| = |σ' * q - σ| * |riPhiUpper σ - 2| := by
      rw [abs_mul, abs_sub_comm]
    calc (σ - σ' * q) * (riPhiUpper σ - 2) ≤ |(σ - σ' * q) * (riPhiUpper σ - 2)| := le_abs_self _
      _ ≤ (2 * c * σ) * 2 := by linarith only [hmul, heq]
      _ ≤ 4 * S_up * c := by nlinarith only [hc_nn, hσ_le_σ', hσ'_hi]
  -- Bound S_dm
  set S_um := ∑ p ∈ z.primesBelow \ z'.primesBelow,
      (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) * uMinus (L / Real.log (p : ℝ) - 1)
  have h_Sdm_le : S_dm ≤ M * S_um + r * (1 - q) := by
    have h1 : S_dm ≤ ∑ p ∈ z.primesBelow \ z'.primesBelow,
        (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) *
          (M * uMinus (L / Real.log (p : ℝ) - 1) + r) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hwt_nn : 0 ≤ mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z') := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by
          exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2.pos
        exact div_nonneg (mertensRough_pos z₀ p).le (mul_nonneg hp_pos.le hVz'.le)
      refine mul_le_mul_of_nonneg_left ?_ hwt_nn
      calc deltaMinus (D / E p) η E z₀ p
          ≤ M * uMinus (σBox (D / E p) η p) + r := h_tail p hp
        _ ≤ M * uMinus (L / Real.log (p : ℝ) - 1) + r := by
            have := mul_le_mul_of_nonneg_left (uMinus_anti (h_σp_ge p hp).1) hM
            linarith
    have h2 : ∑ p ∈ z.primesBelow \ z'.primesBelow,
          (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) *
            (M * uMinus (L / Real.log (p : ℝ) - 1) + r) = M * S_um + r * (1 - q) := by
      have : ∑ p ∈ z.primesBelow \ z'.primesBelow,
            (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) *
              (M * uMinus (L / Real.log (p : ℝ) - 1) + r) =
          (∑ p ∈ z.primesBelow \ z'.primesBelow,
            M * ((mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) *
              uMinus (L / Real.log (p : ℝ) - 1))) +
          (∑ p ∈ z.primesBelow \ z'.primesBelow,
            r * (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z'))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
      rw [this, ← Finset.mul_sum, ← Finset.mul_sum, h_sum_wt]
    exact le_of_le_of_eq h1 h2
  have h_uM_main :
      σ' * uPlus σ' + σ' * S_um ≤ ((915 / 1000 : ℝ) + 18 * c) * (σ * uPlus σ) :=
    deltaPlus_cut_uM_main hC₃ hC₃_nn hη hD hz₀ hz' hz hZ_log hσ_lo hσ_gap hσ'_ge20
  have h_err_sum :
      ((σ' * riPhiUpper σ' - σ * riPhiUpper σ) - 2 * (σ' - σ) + σ' * S_gL) +
          (σ - σ' * q) * (riPhiUpper σ - 2) ≤
        26 * (S_up + 1) ^ 2 * c := by
    have h_sq_ge : S_up ≤ (S_up + 1) ^ 2 := by nlinarith only [hS_up]
    have h24 : 20 * (S_up + 1) ^ 2 * c + 4 * S_up * c ≤ 26 * (S_up + 1) ^ 2 * c := by
      nlinarith only [hc_nn, h_sq_ge]
    exact le_trans (add_le_add h_phi_err h_q_err) h24
  have h_res := @cut_step_combine σ σ' q c M r S_up (uPlus σ) (uPlus σ')
    (deltaPlus D η E z₀ z) (deltaPlus D η E z₀ z')
    ((σ' * riPhiUpper σ' - σ * riPhiUpper σ) - 2 * (σ' - σ) + σ' * S_gL)
    ((σ - σ' * q) * (riPhiUpper σ - 2)) S_dm S_um
    (by linarith only [hσ_lo]) hσ_le_σ' hσ'_hi hS_up hc_nn hZ_log hq_pos hq1 hM hr
    (uPlus_pos (by linarith only [hσ_lo])).le h_master h_err_sum hz'_hi h_Sdm_le h_uM_main
  have h30 : (30 : ℝ) * c = 30 * C₃ / Real.log (z' : ℝ) := by dsimp [c]; ring
  refine le_of_le_of_eq h_res ?_
  rw [h30]

private lemma deltaMinus_cut_phi_err
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_nn : 0 ≤ C₃) {S_up η D : ℝ} (_hS_up : 1 ≤ S_up) (hη : 0 < η) (hD : 1 ≤ D)
    {E : ℕ → ℝ} (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ z' z : ℕ} (hz₀ : 2 ≤ z₀) (hz' : z₀ ≤ z') (hz : z' ≤ z)
    (hZ_log : C₃ / Real.log (z' : ℝ) ≤ 1 / 16)
    (hE_le : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ (p : ℝ) ^ (1 + η))
    (hσ_lo : 2 ≤ σBox D η z) (hσ'_hi : σBox D η z' ≤ S_up) (hσ'_ge20 : 20 ≤ σBox D η z') :
    let σ := σBox D η z
    let σ' := σBox D η z'
    let S_phiU := ∑ p ∈ z.primesBelow \ z'.primesBelow,
      (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) * riPhiUpper (σBox (D / E p) η p)
    (σ * riPhiLower σ - σ' * riPhiLower σ') + σ' * S_phiU ≤
      24 * (S_up + 1) ^ 2 * (C₃ / Real.log (z' : ℝ)) := by
  intro σ σ' S_phiU
  have hlogz' : 0 < Real.log (z' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z'))
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hD_gt_1 : 1 < D := by
    unfold σBox at hσ_lo
    have hlogD : 2 * ((1 + η) * Real.log (z : ℝ)) ≤ Real.log D :=
      (le_div_iff₀ (mul_pos (by linarith) hlogz)).mp hσ_lo
    have : 0 < Real.log D := by nlinarith
    by_contra h1; push Not at h1
    have := Real.log_nonpos (by linarith) h1
    linarith
  set L := Real.log D / (1 + η)
  have hL_pos : 0 < L := div_pos (Real.log_pos hD_gt_1) (by linarith)
  have hσ_eq : σ = L / Real.log (z : ℝ) := by dsimp [σ, L]; unfold σBox; field_simp
  have hσ'_eq : σ' = L / Real.log (z' : ℝ) := by dsimp [σ', L]; unfold σBox; field_simp
  have hσ_le_σ' : σ ≤ σ' := σBox_antitone_z hD hη.le (hz₀.trans hz') hz
  have hVz' := mertensRough_pos z₀ z'
  set c := C₃ / Real.log (z' : ℝ)
  have hc_nn : 0 ≤ c := div_nonneg hC₃_nn hlogz'.le
  have h_σp_ge : ∀ p ∈ z.primesBelow \ z'.primesBelow,
      L / Real.log (p : ℝ) - 1 ≤ σBox (D / E p) η p ∧ 1 ≤ L / Real.log (p : ℝ) - 1 := by
    intro p hp
    have hp_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.pos
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_mem.2.one_lt)
    have hEp_pos : 0 < E p := lt_of_lt_of_le hp_pos (hE_ge p hp_mem.2.pos)
    have h_p_in : p ∈ z.primesBelow \ z₀.primesBelow :=
      Finset.sdiff_subset_sdiff Subset.rfl (Nat.primesBelow_mono hz') hp
    have h1 := σBox_step_ge (lt_of_lt_of_le zero_lt_one hD) hη hp_mem.2.two_le hEp_pos (hE_le p h_p_in)
    have hL_div : L / Real.log (p : ℝ) = Real.log D / ((1 + η) * Real.log (p : ℝ)) := by
      dsimp [L]; field_simp
    have h2 : σ ≤ L / Real.log (p : ℝ) := by
      rw [hσ_eq]
      exact div_le_div_of_nonneg_left hL_pos.le hlogp
        (Real.log_le_log hp_pos (by exact_mod_cast hp_mem.1.le))
    refine ⟨?_, ?_⟩
    · rw [hL_div]; exact h1
    · have : 2 ≤ L / Real.log (p : ℝ) := hσ_lo.trans h2
      linarith
  set gU : ℝ → ℝ := fun t ↦ riPhiUpper (t - 1)
  have hgU_cont : ContinuousOn gU (Set.Icc σ σ') :=
    riPhi_continuous_mono_and_range.1.comp (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ show (1 : ℝ) ≤ t - 1 by linarith [ht.1]
  have hgU_anti : AntitoneOn gU (Set.Icc σ σ') := fun a ha b hb hab ↦
    riPhi_continuous_mono_and_range.2.1 (show (1 : ℝ) ≤ a - 1 by linarith [ha.1])
      (show (1 : ℝ) ≤ b - 1 by linarith [hb.1]) (sub_le_sub_right hab 1)
  have hgU_bounds : ∀ t ∈ Set.Icc σ σ', 1 ≤ gU t ∧ gU t ≤ 4 := by
    intro t ht
    exact ⟨riPhi_continuous_mono_and_range.2.2.1 (t - 1) (by linarith [ht.1]),
      riPhiUpper_le_four (by linarith [ht.1])⟩
  have h_SphiU_le_abel : σ' * S_phiU ≤
      σ' * ∑ p ∈ z.primesBelow \ z'.primesBelow,
        (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) * gU (L / Real.log (p : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ ?_) (by linarith)
    have hwt_nn : 0 ≤ mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z') := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2.pos
      exact div_nonneg (mertensRough_pos z₀ p).le (mul_nonneg hp_pos.le hVz'.le)
    refine mul_le_mul_of_nonneg_left ?_ hwt_nn
    have hσp := h_σp_ge p hp
    exact riPhi_continuous_mono_and_range.2.1 hσp.2 (hσp.2.trans hσp.1) hσp.1
  have h_abel_U := abel_mertensRough_cut_upper hC₃ hC₃_nn hz₀ hz' hz hL_pos
    (by linarith : C₃ / Real.log (z' : ℝ) ≤ 1 / 2)
    (by rw [← hσ_eq, ← hσ'_eq]; exact hgU_cont)
    (by rw [← hσ_eq, ← hσ'_eq]; exact hgU_anti)
    (by rw [← hσ_eq, ← hσ'_eq]; exact fun t ht ↦ by linarith [(hgU_bounds t ht).1])
  rw [← hσ_eq, ← hσ'_eq] at h_abel_U
  have h_gU_int_bound : ∫ t in σ..σ', gU t ≤ 4 * S_up := by
    calc ∫ t in σ..σ', gU t ≤ ∫ _t in σ..σ', (4 : ℝ) := by
          refine intervalIntegral.integral_mono_on hσ_le_σ'
            (hgU_cont.intervalIntegrable_of_Icc hσ_le_σ') intervalIntegrable_const
            fun t ht ↦ (hgU_bounds t ht).2
      _ = 4 * (σ' - σ) := by simp [mul_comm]
      _ ≤ 4 * S_up := by nlinarith only [hσ_lo, hσ_le_σ', hσ'_hi]
  have h_tgU_int_bound : ∫ t in σ..σ', t * gU t ≤ 4 * S_up ^ 2 := by
    have hcont_t : ContinuousOn (fun t ↦ t * gU t) (Set.Icc σ σ') :=
      continuousOn_id.mul hgU_cont
    calc ∫ t in σ..σ', t * gU t ≤ ∫ _t in σ..σ', (4 * S_up : ℝ) := by
          refine intervalIntegral.integral_mono_on hσ_le_σ'
            (hcont_t.intervalIntegrable_of_Icc hσ_le_σ') intervalIntegrable_const
            fun t ht ↦ ?_
          have hg4 := (hgU_bounds t ht).2
          have ht_hi : t ≤ S_up := ht.2.trans hσ'_hi
          have ht_nn : 0 ≤ t := by linarith [ht.1, show (2 : ℝ) ≤ σ from hσ_lo]
          nlinarith only [hg4, ht_hi, ht_nn, hσ_lo, hσ_le_σ', hσ'_hi]
      _ = (4 * S_up) * (σ' - σ) := by simp [mul_comm]; ring
      _ ≤ 4 * S_up ^ 2 := by nlinarith only [hσ_lo, hσ_le_σ', hσ'_hi]
  have h_phi_int := riPhi_integral_inequalities.2 σ σ' hσ_lo hσ_le_σ'
  have h1 : σ * riPhiLower σ - σ' * riPhiLower σ' ≤ - ∫ t in σ..σ', gU t := by
    dsimp [gU]; linarith [h_phi_int]
  have hgU_σ : gU σ ≤ 4 := (hgU_bounds σ ⟨le_rfl, hσ_le_σ'⟩).2
  have hL_eq_σ' : L = σ' * Real.log (z' : ℝ) := by rw [hσ'_eq, div_mul_cancel₀ _ hlogz'.ne']
  have h2C₃_log : 2 * C₃ / Real.log (z' : ℝ) = 2 * c := by dsimp [c]; ring
  have h4C₃_L : 4 * C₃ / L = 4 * c / σ' := by
    rw [hL_eq_σ']; dsimp [c]; field_simp [hlogz'.ne', show σ' ≠ 0 by linarith]
  dsimp only at h_abel_U
  rw [h2C₃_log, h4C₃_L] at h_abel_U
  have h4σ' : 4 * c / σ' ≤ c := by
    have h1' : 4 * c / σ' ≤ 4 * c / 20 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hσ'_ge20
    linarith
  have hterm1 : 2 * c * ∫ t in σ..σ', gU t ≤ 8 * S_up * c := by
    have := mul_le_mul_of_nonneg_left h_gU_int_bound (by linarith : 0 ≤ 2 * c)
    linarith
  have hterm2 : 2 * c * σ * gU σ ≤ 8 * S_up * c := by
    have hsg : σ * gU σ ≤ S_up * 4 :=
      mul_le_mul (hσ_le_σ'.trans hσ'_hi) hgU_σ (by linarith only [(hgU_bounds σ ⟨le_rfl, hσ_le_σ'⟩).1])
        (by linarith only [hσ_lo, hσ_le_σ', hσ'_hi])
    nlinarith only [hc_nn, hsg]
  have h_int_nn : 0 ≤ ∫ t in σ..σ', t * gU t :=
    intervalIntegral.integral_nonneg hσ_le_σ' fun t ht ↦
      mul_nonneg (by linarith [ht.1, show (2 : ℝ) ≤ σ from hσ_lo]) (by linarith [(hgU_bounds t ht).1])
  have hterm3 : (4 * c / σ') * ∫ t in σ..σ', t * gU t ≤ 4 * S_up ^ 2 * c := by
    calc (4 * c / σ') * ∫ t in σ..σ', t * gU t
        ≤ c * ∫ t in σ..σ', t * gU t := mul_le_mul_of_nonneg_right h4σ' h_int_nn
      _ ≤ c * (4 * S_up ^ 2) := mul_le_mul_of_nonneg_left h_tgU_int_bound hc_nn
      _ = 4 * S_up ^ 2 * c := by ring
  have h_dist : (1 + 2 * c) * ∫ t in σ..σ', gU t = (∫ t in σ..σ', gU t) + 2 * c * ∫ t in σ..σ', gU t := by
    ring
  rw [h_dist] at h_abel_U
  have h_comb_abel : σ' * S_phiU ≤
      ((∫ t in σ..σ', gU t) + 2 * c * ∫ t in σ..σ', gU t) + (2 * c * σ) * gU σ +
        (4 * c / σ') * ∫ t in σ..σ', t * gU t := by
    simpa [mul_assoc] using h_SphiU_le_abel.trans h_abel_U
  have h_step2 : σ' * S_phiU - (∫ t in σ..σ', gU t) ≤
      (2 * c * ∫ t in σ..σ', gU t) + (2 * c * σ) * gU σ + (4 * c / σ') * ∫ t in σ..σ', t * gU t := by
    have hs := sub_le_sub_right h_comb_abel (∫ t in σ..σ', gU t)
    have hrhs :
        (((∫ t in σ..σ', gU t) + 2 * c * ∫ t in σ..σ', gU t) + (2 * c * σ) * gU σ +
            (4 * c / σ') * ∫ t in σ..σ', t * gU t) - (∫ t in σ..σ', gU t) =
          (2 * c * ∫ t in σ..σ', gU t) + (2 * c * σ) * gU σ +
            (4 * c / σ') * ∫ t in σ..σ', t * gU t := by ring
    exact le_of_le_of_eq hs hrhs
  have h_step3 :
      (2 * c * ∫ t in σ..σ', gU t) + (2 * c * σ) * gU σ + (4 * c / σ') * ∫ t in σ..σ', t * gU t ≤
        8 * S_up * c + 8 * S_up * c + 4 * S_up ^ 2 * c :=
    add_le_add (add_le_add hterm1 hterm2) hterm3
  calc (σ * riPhiLower σ - σ' * riPhiLower σ') + σ' * S_phiU
      ≤ σ' * S_phiU - (∫ t in σ..σ', gU t) := by linarith only [h1]
    _ ≤ (2 * c * ∫ t in σ..σ', gU t) + (2 * c * σ) * gU σ + (4 * c / σ') * ∫ t in σ..σ', t * gU t := h_step2
    _ ≤ 8 * S_up * c + 8 * S_up * c + 4 * S_up ^ 2 * c := h_step3
    _ ≤ 24 * (S_up + 1) ^ 2 * c := by nlinarith only [hc_nn, hσ_lo, hσ_le_σ', hσ'_hi]

private lemma deltaMinus_cut_uP_main
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_nn : 0 ≤ C₃) {η D : ℝ} (hη : 0 < η) (hD : 1 ≤ D)
    {z₀ z' z : ℕ} (hz₀ : 2 ≤ z₀) (hz' : z₀ ≤ z') (hz : z' ≤ z)
    (hZ_log : C₃ / Real.log (z' : ℝ) ≤ 1 / 16)
    (hσ_lo : 2 ≤ σBox D η z) (hσ_gap : σBox D η z + 18 ≤ σBox D η z') (hσ'_ge20 : 20 ≤ σBox D η z') :
    let L := Real.log D / (1 + η)
    let σ := σBox D η z
    let σ' := σBox D η z'
    let c := C₃ / Real.log (z' : ℝ)
    let S_up_sum := ∑ p ∈ z.primesBelow \ z'.primesBelow,
      (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) * uPlus (L / Real.log (p : ℝ) - 1)
    σ' * uMinus σ' + σ' * S_up_sum ≤ ((915 / 1000 : ℝ) + 18 * c) * (σ * uMinus σ) := by
  intro L σ σ' c S_up_sum
  have hlogz' : 0 < Real.log (z' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z'))
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hD_gt_1 : 1 < D := by
    unfold σBox at hσ_lo
    have hlogD : 2 * ((1 + η) * Real.log (z : ℝ)) ≤ Real.log D :=
      (le_div_iff₀ (mul_pos (by linarith) hlogz)).mp hσ_lo
    have : 0 < Real.log D := by nlinarith
    by_contra h1; push Not at h1
    have := Real.log_nonpos (by linarith) h1
    linarith
  have hL_pos : 0 < L := div_pos (Real.log_pos hD_gt_1) (by linarith)
  have hσ_eq : σ = L / Real.log (z : ℝ) := by dsimp [σ, L]; unfold σBox; field_simp
  have hσ'_eq : σ' = L / Real.log (z' : ℝ) := by dsimp [σ', L]; unfold σBox; field_simp
  have hσ_le_σ' : σ ≤ σ' := σBox_antitone_z hD hη.le (hz₀.trans hz') hz
  have hc_nn : 0 ≤ c := div_nonneg hC₃_nn hlogz'.le
  set gP : ℝ → ℝ := fun t ↦ uPlus (t - 1)
  have hgP_cont : ContinuousOn gP (Set.Icc σ σ') :=
    uPlus_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ show (1 : ℝ) ≤ t - 1 by linarith only [ht.1, show (2 : ℝ) ≤ σ from hσ_lo]
  have hgP_anti : AntitoneOn gP (Set.Icc σ σ') := fun a ha b hb hab ↦
    uPlus_anti (show (1 : ℝ) ≤ a - 1 by linarith only [ha.1, show (2 : ℝ) ≤ σ from hσ_lo])
      (show (1 : ℝ) ≤ b - 1 by linarith only [hb.1, show (2 : ℝ) ≤ σ from hσ_lo])
      (sub_le_sub_right hab 1)
  have hgP_nn : ∀ t ∈ Set.Icc σ σ', 0 ≤ gP t :=
    fun t ht ↦ (uPlus_pos (by linarith only [ht.1, show (2 : ℝ) ≤ σ from hσ_lo])).le
  have h_abel_P := abel_mertensRough_cut_upper hC₃ hC₃_nn hz₀ hz' hz hL_pos
    (by linarith : C₃ / Real.log (z' : ℝ) ≤ 1 / 2)
    (by rw [← hσ_eq, ← hσ'_eq]; exact hgP_cont)
    (by rw [← hσ_eq, ← hσ'_eq]; exact hgP_anti)
    (by rw [← hσ_eq, ← hσ'_eq]; exact hgP_nn)
  dsimp only at h_abel_P
  rw [← hσ_eq, ← hσ'_eq] at h_abel_P
  have hS_up_eq : S_up_sum = ∑ p ∈ z.primesBelow \ z'.primesBelow,
      (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) * gP (L / Real.log (p : ℝ)) := rfl
  rw [← hS_up_eq] at h_abel_P
  have hu_pos : 0 < uMinus σ := uMinus_pos σ
  have h1 : σ' * uMinus σ' ≤ (1 / 200 : ℝ) * (σ * uMinus σ) :=
    sigma_tail_exp_le hσ_lo hσ_gap
  have h2 : ∫ t in σ..σ', gP t ≤ (91 / 100 : ℝ) * (σ * uMinus σ) := by
    have hc1 := uPlus_contract hσ_lo hσ_le_σ'
    have hmul := mul_le_mul_of_nonneg_left hc1 (by linarith : 0 ≤ σ)
    have hσ_ne : σ ≠ 0 := by linarith
    have hcancel : σ * ((1 / σ) * ∫ t in σ..σ', gP t) = ∫ t in σ..σ', gP t := by
      change σ * ((1 / σ) * ∫ t in σ..σ', uPlus (t - 1)) = _
      field_simp [hσ_ne]; rfl
    linarith only [hmul, hcancel]
  have h3 : gP σ ≤ 5 * uMinus σ := uPlus_sub_one_le_five_uMinus hσ_lo
  have h4 : ∫ t in σ..σ', t * gP t ≤ 30 * (σ * uMinus σ) := by
    simpa [gP, mul_assoc] using uPlus_moment_le hσ_lo hσ_le_σ'
  have hL_eq_σ' : L = σ' * Real.log (z' : ℝ) := by rw [hσ'_eq, div_mul_cancel₀ _ hlogz'.ne']
  have h2C₃_log : 2 * C₃ / Real.log (z' : ℝ) = 2 * c := by dsimp [c]; ring
  have h4C₃_L : 4 * C₃ / L = 4 * c / σ' := by
    rw [hL_eq_σ']; dsimp [c]; field_simp [hlogz'.ne', show σ' ≠ 0 by linarith]
  rw [h2C₃_log, h4C₃_L] at h_abel_P
  have h4σ' : 4 * c / σ' ≤ c / 5 := by
    have : 4 * c / σ' ≤ 4 * c / 20 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hσ'_ge20
    linarith
  have h_int_nn : 0 ≤ ∫ t in σ..σ', t * gP t :=
    intervalIntegral.integral_nonneg hσ_le_σ' fun t ht ↦
      mul_nonneg (by linarith [ht.1, show (2 : ℝ) ≤ σ from hσ_lo]) (hgP_nn t ht)
  have h5 : (4 * c / σ') * ∫ t in σ..σ', t * gP t ≤ 6 * c * (σ * uMinus σ) := by
    calc (4 * c / σ') * ∫ t in σ..σ', t * gP t
        ≤ (c / 5) * ∫ t in σ..σ', t * gP t := mul_le_mul_of_nonneg_right h4σ' h_int_nn
      _ ≤ (c / 5) * (30 * (σ * uMinus σ)) := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = 6 * c * (σ * uMinus σ) := by ring
  have h6 : (1 + 2 * c) * ∫ t in σ..σ', gP t ≤ (1 + 2 * c) * ((91 / 100 : ℝ) * (σ * uMinus σ)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h7 : (2 * c * σ) * gP σ ≤ 10 * c * (σ * uMinus σ) := by
    have h3σ : σ * gP σ ≤ σ * (5 * uMinus σ) :=
      mul_le_mul_of_nonneg_left h3 (by linarith only [hσ_lo])
    nlinarith only [hc_nn, h3σ]
  have h8 : (1 + 2 * c) * (91 / 100 : ℝ) + 10 * c + 6 * c + 1 / 200 ≤ 915 / 1000 + 18 * c := by
    linarith
  have h9 : ((1 + 2 * c) * (91 / 100 : ℝ) + 10 * c + 6 * c + 1 / 200) * (σ * uMinus σ) ≤
      (915 / 1000 + 18 * c) * (σ * uMinus σ) :=
    mul_le_mul_of_nonneg_right h8 (mul_pos (by linarith only [hσ_lo]) hu_pos).le
  have h10 : (1 / 200 : ℝ) * (σ * uMinus σ) +
      ((1 + 2 * c) * (∫ t in σ..σ', gP t) + (2 * c * σ) * gP σ +
        (4 * c / σ') * (∫ t in σ..σ', t * gP t)) ≤
      (915 / 1000 + 18 * c) * (σ * uMinus σ) := by
    have hsum := add_le_add (add_le_add (add_le_add (le_refl ((1 / 200 : ℝ) * (σ * uMinus σ))) h6) h7) h5
    refine le_trans (le_of_eq_of_le (by ring) hsum) (le_trans (le_of_eq (by ring)) h9)
  exact le_trans (add_le_add h1 h_abel_P) h10

private lemma deltaMinus_cut_step
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_ge1 : 1 ≤ C₃) {M r S_up : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r) (hS_up : 1 ≤ S_up)
    {η D : ℝ} (hη : 0 < η) (hD : 1 ≤ D)
    {E : ℕ → ℝ} (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ z' z : ℕ} (hz₀ : 2 ≤ z₀) (hz' : z₀ ≤ z') (hz'_ge3 : 3 ≤ z') (hz : z' ≤ z)
    (hZ_log : C₃ / Real.log (z' : ℝ) ≤ 1 / 16)
    (hE_le : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ (p : ℝ) ^ (1 + η))
    (hE_D : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ D)
    (hσ_lo : 2 ≤ σBox D η z) (hσ_gap : σBox D η z + 18 ≤ σBox D η z') (hσ'_hi : σBox D η z' ≤ S_up)
    (hz'_hi : deltaMinus D η E z₀ z' ≤ M * uMinus (σBox D η z') + r)
    (h_tail : ∀ p ∈ z.primesBelow \ z'.primesBelow,
      deltaPlus (D / E p) η E z₀ p ≤ M * uPlus (σBox (D / E p) η p) + r) :
    deltaMinus D η E z₀ z ≤
      M * ((92 / 100 : ℝ) + 30 * C₃ / Real.log (z' : ℝ)) * uMinus (σBox D η z) +
        2 * S_up * r + 30 * (S_up + 1) ^ 2 * (C₃ / Real.log (z' : ℝ)) := by
  have hC₃_nn : 0 ≤ C₃ := by linarith
  have hz'_pos : (0 : ℝ) < (z' : ℝ) := by exact_mod_cast (by omega : 0 < z')
  have hlogz' : 0 < Real.log (z' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z'))
  have hlogz'_ge1 : 1 ≤ Real.log (z' : ℝ) := by
    have h1 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
    have h2 : Real.log 3 ≤ Real.log (z' : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hz'_ge3)
    linarith
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hD_gt_1 : 1 < D := by
    unfold σBox at hσ_lo
    have hlogD : 2 * ((1 + η) * Real.log (z : ℝ)) ≤ Real.log D :=
      (le_div_iff₀ (mul_pos (by linarith) hlogz)).mp hσ_lo
    have : 0 < Real.log D := by nlinarith
    by_contra h1; push Not at h1
    have := Real.log_nonpos (by linarith) h1
    linarith
  set L := Real.log D / (1 + η)
  have hL_pos : 0 < L := div_pos (Real.log_pos hD_gt_1) (by linarith)
  set σ := σBox D η z
  set σ' := σBox D η z'
  have hσ_eq : σ = L / Real.log (z : ℝ) := by dsimp [σ, L]; unfold σBox; field_simp
  have hσ'_eq : σ' = L / Real.log (z' : ℝ) := by dsimp [σ', L]; unfold σBox; field_simp
  have hσ_le_σ' : σ ≤ σ' := σBox_antitone_z hD hη.le (hz₀.trans hz') hz
  have hcut := riBoxRoughMainLower_cut hD hE_ge hz₀ hz' hz hE_D
  set q := mertensRough z₀ z / mertensRough z₀ z'
  have hVz := mertensRough_pos z₀ z
  have hVz' := mertensRough_pos z₀ z'
  have hq_pos : 0 < q := div_pos hVz hVz'
  set c := C₃ / Real.log (z' : ℝ)
  have hc_nn : 0 ≤ c := div_nonneg hC₃_nn hlogz'.le
  have hq_raw := sigma_mertensRatio_diff hC₃ hC₃_nn hz₀ hz' hz hL_pos (by linarith : C₃ / Real.log (z' : ℝ) ≤ 1 / 2)
  dsimp only at hq_raw
  rw [← hσ_eq, ← hσ'_eq] at hq_raw
  have hq1 : σ * (1 - c) ≤ σ' * q := hq_raw.1
  have hq3 : |σ' * q - σ| ≤ 2 * c * σ := by simpa [c, q, mul_div_assoc] using hq_raw.2.2
  have hσ'q_pos : 0 < σ' * q :=
    lt_of_lt_of_le (mul_pos (by linarith only [hσ_lo]) (by linarith only [hZ_log])) hq1
  have h_sum_wt : ∑ p ∈ z.primesBelow \ z'.primesBelow,
      mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z') = 1 - q :=
    sum_mertensRough_sdiff_div_eq hz' hz
  set S_phiU := ∑ p ∈ z.primesBelow \ z'.primesBelow,
      (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) * riPhiUpper (σBox (D / E p) η p)
  set S_dp := ∑ p ∈ z.primesBelow \ z'.primesBelow,
      (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) * deltaPlus (D / E p) η E z₀ p
  have h_master :
      (σ' * q) * deltaMinus D η E z₀ z =
        σ' * deltaMinus D η E z₀ z' +
          ((σ * riPhiLower σ - σ' * riPhiLower σ') + σ' * S_phiU) +
          (σ' * q - σ) * riPhiLower σ +
          σ' * S_dp := by
    have h_div :
        q * (riPhiLower σ - deltaMinus D η E z₀ z) =
          (riPhiLower σ' - deltaMinus D η E z₀ z') - S_phiU - S_dp := by
      have hLHS : q * (riPhiLower σ - deltaMinus D η E z₀ z) =
          riBoxRoughMainLower D E z₀ z / mertensRough z₀ z' := by
        dsimp [q]; unfold deltaMinus; field_simp [hVz.ne', hVz'.ne']; ring
      have hRHS_z' : riPhiLower σ' - deltaMinus D η E z₀ z' =
          riBoxRoughMainLower D E z₀ z' / mertensRough z₀ z' := by
        unfold deltaMinus; ring
      have hRHS_sum : S_phiU + S_dp =
          (∑ p ∈ z.primesBelow \ z'.primesBelow,
              (1 / (p : ℝ)) * riBoxRoughMainUpper (D / E p) E z₀ p) / mertensRough z₀ z' := by
        rw [Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hVp := (mertensRough_pos z₀ p).ne'
        unfold deltaPlus
        field_simp [hVp, hVz'.ne']
        ring
      rw [hLHS, hRHS_z', hcut, sub_div, ← hRHS_sum]; ring
    have hmul := congrArg (fun x : ℝ ↦ σ' * x) h_div
    calc (σ' * q) * deltaMinus D η E z₀ z
        = σ' * q * riPhiLower σ - σ' * (q * (riPhiLower σ - deltaMinus D η E z₀ z)) := by ring
      _ = σ' * q * riPhiLower σ -
            σ' * (riPhiLower σ' - deltaMinus D η E z₀ z' - S_phiU - S_dp) := by rw [hmul]
      _ = σ' * deltaMinus D η E z₀ z' +
            ((σ * riPhiLower σ - σ' * riPhiLower σ') + σ' * S_phiU) +
            (σ' * q - σ) * riPhiLower σ + σ' * S_dp := by ring
  have h_σp_ge : ∀ p ∈ z.primesBelow \ z'.primesBelow,
      L / Real.log (p : ℝ) - 1 ≤ σBox (D / E p) η p ∧ 1 ≤ L / Real.log (p : ℝ) - 1 := by
    intro p hp
    have hp_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.pos
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_mem.2.one_lt)
    have hEp_pos : 0 < E p := lt_of_lt_of_le hp_pos (hE_ge p hp_mem.2.pos)
    have h_p_in : p ∈ z.primesBelow \ z₀.primesBelow :=
      Finset.sdiff_subset_sdiff Subset.rfl (Nat.primesBelow_mono hz') hp
    have h1 := σBox_step_ge (lt_of_lt_of_le zero_lt_one hD) hη hp_mem.2.two_le hEp_pos (hE_le p h_p_in)
    have hL_div : L / Real.log (p : ℝ) = Real.log D / ((1 + η) * Real.log (p : ℝ)) := by
      dsimp [L]; field_simp
    have h2 : σ ≤ L / Real.log (p : ℝ) := by
      rw [hσ_eq]
      exact div_le_div_of_nonneg_left hL_pos.le hlogp
        (Real.log_le_log hp_pos (by exact_mod_cast hp_mem.1.le))
    exact ⟨by linarith, by linarith⟩
  have hσ'_ge20 : 20 ≤ σ' := by linarith
  have h_phi_err : (σ * riPhiLower σ - σ' * riPhiLower σ') + σ' * S_phiU ≤
      24 * (S_up + 1) ^ 2 * c :=
    deltaMinus_cut_phi_err hC₃ hC₃_nn hS_up hη hD hE_ge hz₀ hz' hz hZ_log hE_le hσ_lo hσ'_hi hσ'_ge20
  have h_q_err : (σ' * q - σ) * riPhiLower σ ≤ 2 * S_up * c := by
    have h1 : -(1 / 10 : ℝ) ≤ riPhiLower σ := riPhiLower_ge_neg_one_tenth hσ_lo
    have h2 : riPhiLower σ ≤ 1 := riPhi_continuous_mono_and_range.2.2.2.2.2 σ hσ_lo
    have habs_phi : |riPhiLower σ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmul := mul_le_mul hq3 habs_phi (abs_nonneg _) (mul_nonneg (by linarith) (by linarith))
    calc (σ' * q - σ) * riPhiLower σ ≤ |(σ' * q - σ) * riPhiLower σ| := le_abs_self _
      _ = |σ' * q - σ| * |riPhiLower σ| := abs_mul _ _
      _ ≤ (2 * c * σ) * 1 := hmul
      _ ≤ 2 * S_up * c := by nlinarith only [hc_nn, hσ_le_σ', hσ'_hi]
  -- Bound S_dp
  set S_up_sum := ∑ p ∈ z.primesBelow \ z'.primesBelow,
      (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) * uPlus (L / Real.log (p : ℝ) - 1)
  have h_Sdp_le : S_dp ≤ M * S_up_sum + r * (1 - q) := by
    have h1 : S_dp ≤ ∑ p ∈ z.primesBelow \ z'.primesBelow,
        (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) *
          (M * uPlus (L / Real.log (p : ℝ) - 1) + r) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hwt_nn : 0 ≤ mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z') := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by
          exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2.pos
        exact div_nonneg (mertensRough_pos z₀ p).le (mul_nonneg hp_pos.le hVz'.le)
      refine mul_le_mul_of_nonneg_left ?_ hwt_nn
      have hσp := h_σp_ge p hp
      calc deltaPlus (D / E p) η E z₀ p
          ≤ M * uPlus (σBox (D / E p) η p) + r := h_tail p hp
        _ ≤ M * uPlus (L / Real.log (p : ℝ) - 1) + r := by
            have := mul_le_mul_of_nonneg_left (uPlus_anti hσp.2 (hσp.2.trans hσp.1) hσp.1) hM
            linarith
    have h2 : ∑ p ∈ z.primesBelow \ z'.primesBelow,
          (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) *
            (M * uPlus (L / Real.log (p : ℝ) - 1) + r) = M * S_up_sum + r * (1 - q) := by
      have : ∑ p ∈ z.primesBelow \ z'.primesBelow,
            (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) *
              (M * uPlus (L / Real.log (p : ℝ) - 1) + r) =
          (∑ p ∈ z.primesBelow \ z'.primesBelow,
            M * ((mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z')) *
              uPlus (L / Real.log (p : ℝ) - 1))) +
          (∑ p ∈ z.primesBelow \ z'.primesBelow,
            r * (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z'))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
      rw [this, ← Finset.mul_sum, ← Finset.mul_sum, h_sum_wt]
    exact le_of_le_of_eq h1 h2
  have h_uP_main :
      σ' * uMinus σ' + σ' * S_up_sum ≤ ((915 / 1000 : ℝ) + 18 * c) * (σ * uMinus σ) :=
    deltaMinus_cut_uP_main hC₃ hC₃_nn hη hD hz₀ hz' hz hZ_log hσ_lo hσ_gap hσ'_ge20
  have h_err_sum :
      ((σ * riPhiLower σ - σ' * riPhiLower σ') + σ' * S_phiU) + (σ' * q - σ) * riPhiLower σ ≤
        26 * (S_up + 1) ^ 2 * c := by
    have h_sq_ge : S_up ≤ (S_up + 1) ^ 2 := by nlinarith only [hS_up]
    have h26 : 24 * (S_up + 1) ^ 2 * c + 2 * S_up * c ≤ 26 * (S_up + 1) ^ 2 * c := by
      nlinarith only [hc_nn, h_sq_ge]
    exact le_trans (add_le_add h_phi_err h_q_err) h26
  have h_res := @cut_step_combine σ σ' q c M r S_up (uMinus σ) (uMinus σ')
    (deltaMinus D η E z₀ z) (deltaMinus D η E z₀ z')
    ((σ * riPhiLower σ - σ' * riPhiLower σ') + σ' * S_phiU)
    ((σ' * q - σ) * riPhiLower σ) S_dp S_up_sum
    hσ_lo hσ_le_σ' hσ'_hi hS_up hc_nn hZ_log hq_pos hq1 hM hr
    (uMinus_pos σ).le h_master h_err_sum hz'_hi h_Sdp_le h_uP_main
  have h30 : (30 : ℝ) * c = 30 * C₃ / Real.log (z' : ℝ) := by dsimp [c]; ring
  refine le_of_le_of_eq h_res ?_
  rw [h30]

private lemma log_succ_ratio_le {w : ℕ} (hw : 2000 ≤ w) :
    Real.log ((w : ℝ) + 1) / Real.log (w : ℝ) ≤ 1 + 1 / ((w : ℝ) * Real.log (w : ℝ)) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hlogw : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < w))
  have h1 : Real.log ((w : ℝ) + 1) - Real.log (w : ℝ) = Real.log (1 + 1 / (w : ℝ)) := by
    rw [← Real.log_div (by linarith) hw_pos.ne']
    congr 1; field_simp [hw_pos.ne']
  have h2 : Real.log (1 + 1 / (w : ℝ)) ≤ 1 / (w : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (w : ℝ) by positivity)
    linarith
  have h_mul : Real.log ((w : ℝ) + 1) ≤ (1 + 1 / ((w : ℝ) * Real.log (w : ℝ))) * Real.log (w : ℝ) := by
    have h_rhs : (1 + 1 / ((w : ℝ) * Real.log (w : ℝ))) * Real.log (w : ℝ) = Real.log (w : ℝ) + 1 / (w : ℝ) := by
      field_simp [hw_pos.ne', hlogw.ne']
    linarith
  exact (div_le_iff₀ hlogw).mpr h_mul

private lemma deltaPlus_1_3_base
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_ge1 : 1 ≤ C₃) {K₀ M r : ℝ} (hK₀ : 1 ≤ K₀) (hM : 0 ≤ M) (hr : 0 ≤ r)
    {η D : ℝ} (hη : 0 < η) (hD : 1 ≤ D)
    {E : ℕ → ℝ} (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ z : ℕ} (hz₀_ge : 2000 ≤ z₀) (hz : z₀ ≤ z)
    (hZ_log : C₃ / Real.log (z₀ : ℝ) ≤ 1 / 16)
    (hσ_lo : 1 ≤ σBox D η z) (hσ_hi : σBox D η z < 3)
    (h_floor : ⌊D ^ (1 / (3 * (1 + η)))⌋₊ ≤ z₀) :
    let σ := σBox D η z
    let c₀ := C₃ / Real.log (z₀ : ℝ)
    (mertensRough z₀ z₀ / mertensRough z₀ z) *
        (riBoxRoughMainUpper D E z₀ z₀ / mertensRough z₀ z₀) - riPhiUpper σ ≤
      M * (1 + 3 * c₀) * uPlus σ + 4 * r +
        100 * (4 + K₀) * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) := by
  intro σ c₀
  have hz₀2 : 2 ≤ z₀ := by omega
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hlogz₀ : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hC₃_nn : 0 ≤ C₃ := by linarith
  have hc₀_nn : 0 ≤ c₀ := div_nonneg hC₃_nn hlogz₀.le
  have hlogD_pos : 0 < Real.log D := by
    have hσ_lo' : 1 ≤ σBox D η z := hσ_lo
    unfold σBox at hσ_lo'
    have := (le_div_iff₀ (mul_pos (by linarith) hlogz)).mp hσ_lo'
    nlinarith
  have h_main_wt : mertensRough z₀ z₀ / mertensRough z₀ z ≤
      (Real.log (z : ℝ) / Real.log (z₀ : ℝ)) * (1 + C₃ / Real.log (z₀ : ℝ)) :=
    mertensRough_cut_ratio_le hC₃ hz₀2 (le_refl z₀) hz
  have h_z0_val : riBoxRoughMainUpper D E z₀ z₀ / mertensRough z₀ z₀ = 1 := by
    have h1 : riBoxRoughMainUpper D E z₀ z₀ = 1 := by
      simpa using (riBoxRough_siftedCount_bounds_and_recursion hD hE_ge hz₀2 (le_refl z₀)
        (fun p hp ↦ by simp at hp)).2.1
    have h2 : mertensRough z₀ z₀ = 1 := by simp [mertensRough]
    rw [h1, h2, div_one]
  rw [h_z0_val, mul_one]
  have h_D_lt : D ^ (1 / (3 * (1 + η))) < (z₀ : ℝ) + 1 := by
    have hlt := Nat.lt_floor_add_one (D ^ (1 / (3 * (1 + η))))
    have hle : (⌊D ^ (1 / (3 * (1 + η)))⌋₊ : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast h_floor
    linarith
  have h_logD_lt : Real.log D < 3 * (1 + η) * Real.log ((z₀ : ℝ) + 1) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos (by linarith) _) h_D_lt
    rw [Real.log_rpow (by linarith)] at h1
    have h_pos_den : 0 < 3 * (1 + η) := by linarith
    have h2 : Real.log D / (3 * (1 + η)) < Real.log ((z₀ : ℝ) + 1) := by
      calc Real.log D / (3 * (1 + η)) = (1 / (3 * (1 + η))) * Real.log D := by ring
        _ < Real.log ((z₀ : ℝ) + 1) := h1
    have h3 := (div_lt_iff₀ h_pos_den).mp h2
    linarith
  have h_ratio_lt : Real.log (z : ℝ) / Real.log (z₀ : ℝ) ≤
      (3 * (Real.log ((z₀ : ℝ) + 1) / Real.log (z₀ : ℝ))) / σ := by
    have hσ_pos : 0 < σ := by linarith
    have h_eq : Real.log (z : ℝ) = Real.log D / ((1 + η) * σ) := by
      dsimp [σ]; unfold σBox
      field_simp [hlogz.ne', show 1 + η ≠ 0 by linarith, hlogD_pos.ne']
    rw [h_eq]
    calc (Real.log D / ((1 + η) * σ)) / Real.log (z₀ : ℝ)
        ≤ ((3 * (1 + η) * Real.log ((z₀ : ℝ) + 1)) / ((1 + η) * σ)) / Real.log (z₀ : ℝ) := by
          refine div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right h_logD_lt.le (mul_pos (by linarith) hσ_pos).le) hlogz₀.le
      _ = (3 * (Real.log ((z₀ : ℝ) + 1) / Real.log (z₀ : ℝ))) / σ := by
          field_simp [show 1 + η ≠ 0 by linarith, hσ_pos.ne', hlogz₀.ne']
  have h_step_z0 := log_succ_ratio_le hz₀_ge
  have h_inv_z0 : 1 / ((z₀ : ℝ) * Real.log (z₀ : ℝ)) ≤ 1 / 1000 := by
    have hlog7 : 1 ≤ Real.log (z₀ : ℝ) := by
      have h1 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
      have h2 : Real.log 3 ≤ Real.log (z₀ : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ z₀))
      linarith
    have : 1000 ≤ (z₀ : ℝ) * Real.log (z₀ : ℝ) := by
      have : (2000 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast hz₀_ge
      nlinarith
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) this
  have h_phi_val : riPhiUpper σ = riM / σ := by
    unfold riPhiUpper; simp only [show σ ≤ 3 from hσ_hi.le, ↓reduceIte]
  have h_riM_lo : (358 / 100 : ℝ) ≤ riM := riM_and_riDeltaL_bounds.1
  have h_wt_le_phi : mertensRough z₀ z₀ / mertensRough z₀ z ≤ riPhiUpper σ := by
    have h1 : Real.log ((z₀ : ℝ) + 1) / Real.log (z₀ : ℝ) ≤ 1001 / 1000 := by linarith
    have h2 : 1 + C₃ / Real.log (z₀ : ℝ) ≤ 17 / 16 := by linarith
    have h3 : (3 * (1001 / 1000 : ℝ)) * (17 / 16 : ℝ) ≤ 358 / 100 := by norm_num
    have h_r1 : Real.log (z : ℝ) / Real.log (z₀ : ℝ) ≤ (3 * (1001 / 1000 : ℝ)) / σ :=
      h_ratio_lt.trans (div_le_div_of_nonneg_right (by linarith) (by linarith : 0 ≤ σ))
    calc mertensRough z₀ z₀ / mertensRough z₀ z
        ≤ (Real.log (z : ℝ) / Real.log (z₀ : ℝ)) * (1 + C₃ / Real.log (z₀ : ℝ)) := h_main_wt
      _ ≤ ((3 * (1001 / 1000 : ℝ)) / σ) * (17 / 16 : ℝ) :=
          mul_le_mul h_r1 h2 (by linarith [hC₃_nn, hlogz₀]) (by positivity)
      _ = ((3 * (1001 / 1000 : ℝ)) * (17 / 16 : ℝ)) / σ := by ring
      _ ≤ (358 / 100 : ℝ) / σ := div_le_div_of_nonneg_right h3 (by linarith)
      _ ≤ riM / σ := div_le_div_of_nonneg_right h_riM_lo (by linarith)
      _ = riPhiUpper σ := h_phi_val.symm
  have h_rhs_nn : 0 ≤ M * (1 + 3 * c₀) * uPlus σ + 4 * r +
      100 * (4 + K₀) * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) := by
    have h4 : 0 ≤ M * (1 + 3 * c₀) * uPlus σ :=
      mul_nonneg (mul_nonneg hM (by linarith)) (uPlus_pos (by linarith)).le
    have h5 : 0 ≤ 100 * (4 + K₀) * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) := by positivity
    linarith
  linarith

private lemma deltaPlus_1_3_tail_alg
    {σ σ'' c₀ K₀ M r u u'' phi'' phi q_w val'' : ℝ}
    (hσ : 1 ≤ σ) (hσ'' : 3 ≤ σ'') (hσ''_3003 : σ'' ≤ 3003 / 1000)
    (hc₀_nn : 0 ≤ c₀) (hc₀_16 : c₀ ≤ 1 / 16) (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hu_nn : 0 ≤ u) (_hq_w_nn : 0 ≤ q_w) (hq_w_le : q_w ≤ (σ'' / σ) * (1 + c₀))
    (h_val''_nn : 0 ≤ val'') (h_expand : val'' ≤ phi'' + (M * u'' + r))
    (h_phi_diff : σ'' * phi'' - σ * phi ≤ 3 * c₀)
    (_h_phi''_nn : 0 ≤ phi'') (h_phi''_le4 : phi'' ≤ 4)
    (h_u_ratio : (σ'' / σ) * u'' ≤ (1 + c₀) * u)
    (h_err_tiny : 20 * c₀ ≤ 100 * (4 + K₀) * (η_err : ℝ)) :
    q_w * val'' - phi ≤ M * (1 + 3 * c₀) * u + 4 * r + 100 * (4 + K₀) * η_err := by
  have hσ_pos : 0 < σ := by linarith
  have h1 : q_w * val'' ≤ ((σ'' / σ) * (1 + c₀)) * (phi'' + (M * u'' + r)) :=
    mul_le_mul hq_w_le h_expand h_val''_nn
      (mul_nonneg (div_nonneg (by linarith) hσ_pos.le) (by linarith))
  have h_prod_le : σ'' * phi'' ≤ 13 := by nlinarith only [hσ'', hσ''_3003, h_phi''_le4]
  have h_phi_part : (σ'' / σ) * (1 + c₀) * phi'' - phi ≤ 20 * c₀ := by
    have heq : (σ'' / σ) * (1 + c₀) * phi'' - phi =
        ((σ'' * phi'' - σ * phi) + c₀ * (σ'' * phi'')) / σ := by
      field_simp [hσ_pos.ne']; ring
    rw [heq, div_le_iff₀ hσ_pos]
    calc (σ'' * phi'' - σ * phi) + c₀ * (σ'' * phi'')
        ≤ 3 * c₀ + 13 * c₀ := by nlinarith only [h_phi_diff, h_prod_le, hc₀_nn]
      _ ≤ (20 * c₀) * 1 := by linarith only [hc₀_nn]
      _ ≤ (20 * c₀) * σ := mul_le_mul_of_nonneg_left hσ (by linarith only [hc₀_nn])
  have h_M_part : ((σ'' / σ) * (1 + c₀)) * (M * u'') ≤ M * (1 + 3 * c₀) * u := by
    have h1pc : (1 + c₀) * (1 + c₀) ≤ 1 + 3 * c₀ := by nlinarith only [hc₀_nn, hc₀_16]
    calc ((σ'' / σ) * (1 + c₀)) * (M * u'')
        = M * ((1 + c₀) * ((σ'' / σ) * u'')) := by ring
      _ ≤ M * ((1 + c₀) * ((1 + c₀) * u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_u_ratio (by linarith)) hM
      _ = M * ((1 + c₀) * (1 + c₀)) * u := by ring
      _ ≤ M * (1 + 3 * c₀) * u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1pc hM) hu_nn
  have h_r_part : ((σ'' / σ) * (1 + c₀)) * r ≤ 4 * r := by
    have h1r : σ'' / σ ≤ 3003 / 1000 := by
      calc σ'' / σ ≤ 3003 / 1000 / σ := div_le_div_of_nonneg_right hσ''_3003 hσ_pos.le
        _ ≤ (3003 / 1000 : ℝ) / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hσ
        _ = 3003 / 1000 := by ring
    have h2r : (σ'' / σ) * (1 + c₀) ≤ (3003 / 1000 : ℝ) * (17 / 16 : ℝ) :=
      mul_le_mul h1r (by linarith) (by linarith) (by norm_num)
    have h3r : (3003 / 1000 : ℝ) * (17 / 16 : ℝ) ≤ 4 := by norm_num
    exact mul_le_mul_of_nonneg_right (h2r.trans h3r) hr
  linarith only [h1, h_phi_part, h_M_part, h_r_part, h_err_tiny]

private lemma deltaPlus_1_3_tail
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_ge1 : 1 ≤ C₃) {K₀ M r : ℝ} (hK₀ : 1 ≤ K₀) (hM : 0 ≤ M) (hr : 0 ≤ r)
    {η D : ℝ} (hη : 0 < η) (hD : 1 ≤ D)
    {E : ℕ → ℝ} (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ z : ℕ} (hz₀_ge : 2000 ≤ z₀) (hz : z₀ ≤ z)
    (hZ_log : C₃ / Real.log (z₀ : ℝ) ≤ 1 / 16)
    (hE_D : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ D)
    (hσ_lo : 1 ≤ σBox D η z) (hσ_hi : σBox D η z < 3)
    (hz''_gt : z₀ < ⌊D ^ (1 / (3 * (1 + η)))⌋₊)
    (hz''_le_z : ⌊D ^ (1 / (3 * (1 + η)))⌋₊ ≤ z)
    (h_cut : deltaPlus D η E z₀ ⌊D ^ (1 / (3 * (1 + η)))⌋₊ ≤
      M * uPlus (σBox D η ⌊D ^ (1 / (3 * (1 + η)))⌋₊) + r) :
    let z'' := ⌊D ^ (1 / (3 * (1 + η)))⌋₊
    let σ := σBox D η z
    let c₀ := C₃ / Real.log (z₀ : ℝ)
    (mertensRough z₀ z'' / mertensRough z₀ z) *
        (riBoxRoughMainUpper D E z₀ z'' / mertensRough z₀ z'') - riPhiUpper σ ≤
      M * (1 + 3 * c₀) * uPlus σ + 4 * r +
        100 * (4 + K₀) * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) := by
  intro z'' σ c₀
  have hz₀2 : 2 ≤ z₀ := by omega
  have hz₀_le_z'' : z₀ ≤ z'' := hz''_gt.le
  have hz''_ge2000 : 2000 ≤ z'' := by omega
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hz''_pos : (0 : ℝ) < (z'' : ℝ) := by exact_mod_cast (by omega : 0 < z'')
  have hlogz₀ : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hlogz'' : 0 < Real.log (z'' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z''))
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hC₃_nn : 0 ≤ C₃ := by linarith
  have hc₀_nn : 0 ≤ c₀ := div_nonneg hC₃_nn hlogz₀.le
  have hVz := mertensRough_pos z₀ z
  have hVz'' := mertensRough_pos z₀ z''
  have h_main_wt : mertensRough z₀ z'' / mertensRough z₀ z ≤
      (Real.log (z : ℝ) / Real.log (z'' : ℝ)) * (1 + C₃ / Real.log (z'' : ℝ)) :=
    mertensRough_cut_ratio_le hC₃ hz₀2 hz₀_le_z'' hz''_le_z
  have hc''_le : C₃ / Real.log (z'' : ℝ) ≤ c₀ :=
    div_le_div_of_nonneg_left hC₃_nn hlogz₀ (Real.log_le_log hz₀_pos (by exact_mod_cast hz₀_le_z''))
  have hlog_inv : 1 / ((z'' : ℝ) * Real.log (z'' : ℝ)) ≤ c₀ := by
    have h1 : (1 : ℝ) ≤ (z'' : ℝ) := by exact_mod_cast (by omega : 1 ≤ z'')
    have h2 : 1 / ((z'' : ℝ) * Real.log (z'' : ℝ)) ≤ 1 / Real.log (z₀ : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one hlogz₀
        (calc Real.log (z₀ : ℝ) ≤ Real.log (z'' : ℝ) :=
              Real.log_le_log hz₀_pos (by exact_mod_cast hz₀_le_z'')
          _ ≤ (z'' : ℝ) * Real.log (z'' : ℝ) := le_mul_of_one_le_left hlogz''.le h1)
    have h3 : 1 / Real.log (z₀ : ℝ) ≤ C₃ / Real.log (z₀ : ℝ) :=
      div_le_div_of_nonneg_right hC₃_ge1 hlogz₀.le
    exact h2.trans h3
  have h_err_tiny : 20 * c₀ ≤ 100 * (4 + K₀) * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) := by
    have h_ge : 8 * C₃ ≤ 8 * C₃ + 6 := by linarith
    have h1 : 8 * c₀ ≤ (8 * C₃ + 6) / Real.log (z₀ : ℝ) := by
      calc 8 * c₀ = (8 * C₃) / Real.log (z₀ : ℝ) := by dsimp [c₀]; ring
        _ ≤ (8 * C₃ + 6) / Real.log (z₀ : ℝ) := div_le_div_of_nonneg_right h_ge hlogz₀.le
    nlinarith
  have hlogD_pos : 0 < Real.log D := by
    have hσ_lo' : 1 ≤ σBox D η z := hσ_lo
    unfold σBox at hσ_lo'
    have := (le_div_iff₀ (mul_pos (by linarith) hlogz)).mp hσ_lo'
    nlinarith
  set σ'' := σBox D η z''
  have hσ''_ge3 : 3 ≤ σ'' := by
    have h1 : (z'' : ℝ) ≤ D ^ (1 / (3 * (1 + η))) :=
      Nat.floor_le (Real.rpow_pos_of_pos (by linarith) _).le
    have h2 : Real.log (z'' : ℝ) ≤ Real.log D / (3 * (1 + η)) := by
      have := Real.log_le_log hz''_pos h1
      rw [Real.log_rpow (by linarith)] at this
      linarith [show (1 / (3 * (1 + η))) * Real.log D = Real.log D / (3 * (1 + η)) by ring]
    have h3 := (le_div_iff₀ (by linarith : 0 < 3 * (1 + η))).mp h2
    dsimp [σ'']; unfold σBox
    rw [le_div_iff₀ (mul_pos (by linarith) hlogz'')]
    linarith
  have hσ''_lt : σ'' < 3 * (Real.log ((z'' : ℝ) + 1) / Real.log (z'' : ℝ)) := by
    have h1 : D ^ (1 / (3 * (1 + η))) < (z'' : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : Real.log D / (3 * (1 + η)) < Real.log ((z'' : ℝ) + 1) := by
      have := Real.log_lt_log (Real.rpow_pos_of_pos (by linarith) _) h1
      rw [Real.log_rpow (by linarith)] at this
      linarith [show (1 / (3 * (1 + η))) * Real.log D = Real.log D / (3 * (1 + η)) by ring]
    dsimp [σ'']; unfold σBox
    rw [div_lt_iff₀ (mul_pos (by linarith) hlogz'')]
    calc Real.log D < 3 * (1 + η) * Real.log ((z'' : ℝ) + 1) := by
          have := (div_lt_iff₀ (by linarith : 0 < 3 * (1 + η))).mp h2; linarith
      _ = (3 * (Real.log ((z'' : ℝ) + 1) / Real.log (z'' : ℝ))) * ((1 + η) * Real.log (z'' : ℝ)) := by
          field_simp [hlogz''.ne']
  have h_step_z'' := log_succ_ratio_le hz''_ge2000
  have h_inv_z''_1000 : 1 / ((z'' : ℝ) * Real.log (z'' : ℝ)) ≤ 1 / 1000 := by
    have hlog1 : 1 ≤ Real.log (z'' : ℝ) := by
      have h1 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
      have h2 : Real.log 3 ≤ Real.log (z'' : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ z''))
      linarith
    have : 1000 ≤ (z'' : ℝ) * Real.log (z'' : ℝ) := by
      have : (2000 : ℝ) ≤ (z'' : ℝ) := by exact_mod_cast hz''_ge2000
      nlinarith
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) this
  have hσ''_le_3c : σ'' ≤ 3 * (1 + c₀) := by linarith
  have hσ''_le_3003 : σ'' ≤ 3003 / 1000 := by linarith
  have h_ratio_σ : Real.log (z : ℝ) / Real.log (z'' : ℝ) = σ'' / σ := by
    dsimp [σ, σ'']; unfold σBox
    field_simp [hlogD_pos.ne', hlogz.ne', hlogz''.ne', show 1 + η ≠ 0 by linarith]
  have h_wt_le : mertensRough z₀ z'' / mertensRough z₀ z ≤ (σ'' / σ) * (1 + c₀) := by
    rw [h_ratio_σ] at h_main_wt
    have hσ_pos : 0 < σ := by linarith
    exact h_main_wt.trans (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) hσ_pos.le))
  have h_expand : riBoxRoughMainUpper D E z₀ z'' / mertensRough z₀ z'' ≤
      riPhiUpper σ'' + (M * uPlus σ'' + r) := by
    have heq : riBoxRoughMainUpper D E z₀ z'' / mertensRough z₀ z'' =
        riPhiUpper σ'' + deltaPlus D η E z₀ z'' := by
      unfold deltaPlus; ring
    linarith only [heq, h_cut]
  have h_val''_nn : 0 ≤ riBoxRoughMainUpper D E z₀ z'' / mertensRough z₀ z'' :=
    div_nonneg (le_trans (mertensRough_pos z₀ z'').le
      (riBoxRough_siftedCount_bounds_and_recursion hD hE_ge hz₀2 hz₀_le_z''
        (fun p hp ↦ hE_D p (Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hz''_le_z) Subset.rfl hp))).2.2.2.2)
      hVz''.le
  have h_phi_diff : σ'' * riPhiUpper σ'' - σ * riPhiUpper σ ≤ 3 * c₀ := by
    have h_phi3 : 3 * riPhiUpper 3 = σ * riPhiUpper σ := by
      have h1 : riPhiUpper 3 = riM / 3 := by unfold riPhiUpper; simp
      have h2 : riPhiUpper σ = riM / σ := by unfold riPhiUpper; simp only [show σ ≤ 3 from hσ_hi.le, ↓reduceIte]
      rw [h1, h2]; field_simp [show σ ≠ 0 by linarith]
    have h_int3 := riPhi_integral_inequalities.1 3 σ'' (le_refl 3) hσ''_ge3
    have h_int_le : ∫ t in (3 : ℝ)..σ'', riPhiLower (t - 1) ≤ σ'' - 3 := by
      calc ∫ t in (3 : ℝ)..σ'', riPhiLower (t - 1)
          ≤ ∫ _t in (3 : ℝ)..σ'', (1 : ℝ) := by
            have hc : ContinuousOn (fun x : ℝ ↦ riPhiLower (x - 1)) (Set.Icc 3 σ'') := by
              refine riPhi_continuous_mono_and_range.2.2.2.1.comp
                (continuous_id.sub continuous_const).continuousOn ?_
              intro x hx
              exact Set.mem_Ici.mpr (by linarith [hx.1])
            refine intervalIntegral.integral_mono_on hσ''_ge3 (hc.intervalIntegrable_of_Icc hσ''_ge3)
              intervalIntegrable_const fun t ht ↦ ?_
            exact riPhi_continuous_mono_and_range.2.2.2.2.2 (t - 1) (by linarith [ht.1])
        _ = σ'' - 3 := by simp
    have : σ'' - 3 ≤ 3 * c₀ := by linarith [h_step_z'', hlog_inv]
    linarith
  have h_phi_σ''_le4 : riPhiUpper σ'' ≤ 4 := riPhiUpper_le_four (by linarith)
  have h_phi_σ''_pos : 0 ≤ riPhiUpper σ'' := by
    linarith [riPhi_continuous_mono_and_range.2.2.1 σ'' (by linarith)]
  have h_ratio_u : (σ'' / σ) * uPlus σ'' ≤ (1 + c₀) * uPlus σ := by
    have hu_eq : uPlus σ = 3 * Real.exp (-3) / σ := by
      unfold uPlus; simp only [show σ < 3 from hσ_hi, ↓reduceIte]; ring
    have hu''_le : uPlus σ'' ≤ Real.exp (-3) := by
      unfold uPlus; simp only [not_lt.mpr hσ''_ge3, ↓reduceIte]
      exact Real.exp_le_exp.mpr (by linarith)
    have hσ''_div3 : σ'' / 3 ≤ 1 + c₀ := by linarith [h_step_z'', hlog_inv]
    calc (σ'' / σ) * uPlus σ''
        ≤ (σ'' / σ) * Real.exp (-3) :=
          mul_le_mul_of_nonneg_left hu''_le
            (div_nonneg (by linarith only [hσ''_ge3]) (by linarith only [hσ_lo]))
      _ = (σ'' / 3) * (3 * Real.exp (-3) / σ) := by ring
      _ = (σ'' / 3) * uPlus σ := by rw [hu_eq]
      _ ≤ (1 + c₀) * uPlus σ :=
          mul_le_mul_of_nonneg_right hσ''_div3 (uPlus_pos (by linarith only [hσ_lo])).le
  exact deltaPlus_1_3_tail_alg hσ_lo hσ''_ge3 hσ''_le_3003 hc₀_nn hZ_log hM hr
    (uPlus_pos (by linarith only [hσ_lo])).le (div_nonneg hVz''.le hVz.le) h_wt_le
    h_val''_nn h_expand h_phi_diff h_phi_σ''_pos h_phi_σ''_le4 h_ratio_u h_err_tiny

private lemma deltaPlus_1_3_step
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_ge1 : 1 ≤ C₃) {K₀ M r : ℝ} (hK₀ : 1 ≤ K₀) (hM : 0 ≤ M) (hr : 0 ≤ r)
    {η D : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 10) (hD : 1 ≤ D)
    {E : ℕ → ℝ} (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ z : ℕ} (hz₀_ge : 2000 ≤ z₀) (hz : z₀ ≤ z)
    (hZ_log : C₃ / Real.log (z₀ : ℝ) ≤ 1 / 16)
    (hE_le : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ (p : ℝ) ^ (1 + η))
    (hE_D : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ D)
    (hσ_lo : 1 ≤ σBox D η z) (hσ_hi : σBox D η z < 3)
    (h_cut : deltaPlus D η E z₀ (max z₀ ⌊D ^ (1 / (3 * (1 + η)))⌋₊) ≤
      M * uPlus (σBox D η (max z₀ ⌊D ^ (1 / (3 * (1 + η)))⌋₊)) + r)
    (hIH : ∀ w : ℕ, w < z → ∀ (D' : ℝ), 1 ≤ D' → z₀ ≤ w →
      (∀ r ∈ w.primesBelow \ z₀.primesBelow, E r ≤ D') →
      (3 ≤ σBox D' η w → deltaPlus D' η E z₀ w ≤ K₀ * uPlus (σBox D' η w)) ∧
      (1 ≤ σBox D' η w → σBox D' η w < 3 → deltaPlus D' η E z₀ w ≤ K₀ * uPlus (σBox D' η w))) :
    deltaPlus D η E z₀ z ≤
      M * (1 + 3 * C₃ / Real.log (z₀ : ℝ)) * uPlus (σBox D η z) + 4 * r +
        700 * (4 + K₀) * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) := by
  have hz₀2 : 2 ≤ z₀ := by omega
  have hz₀_ge100 : 100 ≤ z₀ := by omega
  have hz₀_ge1000 : 1000 ≤ z₀ := by omega
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hlogz₀ : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hZ_log8 : C₃ / Real.log (z₀ : ℝ) ≤ 1 / 8 := by linarith
  obtain ⟨hz''_le_z, h_strip_wt⟩ :=
    extra_strip_measure_le hC₃ hC₃_ge1 hη hη_le hD hE_ge hz₀_ge100 hz hZ_log8 hσ_lo hσ_hi
  set z'' := max z₀ ⌊D ^ (1 / (3 * (1 + η)))⌋₊
  have hz₀_le_z'' : z₀ ≤ z'' := le_max_left _ _
  have hall_z'' : ∀ p ∈ z''.primesBelow \ z₀.primesBelow, (E p) ^ 3 < D := by
    intro p hp
    have hp_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
    have hz''_gt : z₀ < z'' := by
      by_contra hle
      have h_eq : z'' = z₀ := le_antisymm (not_lt.mp hle) hz₀_le_z''
      rw [h_eq, Finset.sdiff_self] at hp
      exact Finset.notMem_empty p hp
    have hz''_eq : z'' = ⌊D ^ (1 / (3 * (1 + η)))⌋₊ := max_eq_right_of_lt (by omega)
    have hp_lt_floor : p < ⌊D ^ (1 / (3 * (1 + η)))⌋₊ := by
      have hp1 : p < z'' := hp_mem.1
      rwa [hz''_eq] at hp1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.pos
    have hEp_pos : 0 < E p := lt_of_lt_of_le hp_pos (hE_ge p hp_mem.2.pos)
    have hp_lt_D : (p : ℝ) < D ^ (1 / (3 * (1 + η))) := by
      have h1 : (p + 1 : ℕ) ≤ ⌊D ^ (1 / (3 * (1 + η)))⌋₊ := hp_lt_floor
      have h2 : ((p + 1 : ℕ) : ℝ) ≤ D ^ (1 / (3 * (1 + η))) :=
        (Nat.le_floor_iff (by positivity)).mp h1
      push_cast at h2; linarith
    have hp_in_z : p ∈ z.primesBelow \ z₀.primesBelow :=
      Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hz''_le_z) Subset.rfl hp
    have hEp_lt_D3 : E p < D ^ (1 / 3 : ℝ) := by
      calc E p ≤ (p : ℝ) ^ (1 + η) := hE_le p hp_in_z
        _ < (D ^ (1 / (3 * (1 + η)))) ^ (1 + η) :=
          Real.rpow_lt_rpow hp_pos.le hp_lt_D (by linarith)
        _ = D ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_mul (by linarith)]
          congr 1; field_simp [show (1 + η) ≠ 0 by linarith]
    have h_pow_lt : (E p) ^ 3 < (D ^ (1 / 3 : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hEp_lt_D3 hEp_pos.le (n := 3) (by decide)
    have h_pow_eq : (D ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = D := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    exact lt_of_lt_of_eq h_pow_lt h_pow_eq
  have hcut := riBoxRoughMainUpper_cut hD hE_ge hz₀2 hz₀_le_z'' hz''_le_z hE_D hall_z''
  set strip := (z.primesBelow \ z''.primesBelow).filter (fun p ↦ (E p) ^ 3 < D)
  have hVz := mertensRough_pos z₀ z
  have hVz'' := mertensRough_pos z₀ z''
  set σ := σBox D η z
  set c₀ := C₃ / Real.log (z₀ : ℝ)
  have hC₃_nn : 0 ≤ C₃ := by linarith
  have hc₀_nn : 0 ≤ c₀ := div_nonneg hC₃_nn hlogz₀.le
  have h_strip_term :
      (∑ p ∈ strip, (1 / (p : ℝ)) * (mertensRough z₀ p - riBoxRoughMainLower (D / E p) E z₀ p)) /
          mertensRough z₀ z ≤
        600 * (4 + K₀) * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) := by
    have h1 : ∀ p ∈ strip,
        (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z)) *
          (1 - riBoxRoughMainLower (D / E p) E z₀ p / mertensRough z₀ p) ≤
          (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z)) * (100 * (4 + K₀)) := by
      intro p hp
      have hp_sdiff := (Finset.mem_filter.mp hp).1
      have hp_cube := (Finset.mem_filter.mp hp).2
      have hp_in_z : p ∈ z.primesBelow \ z₀.primesBelow :=
        Finset.sdiff_subset_sdiff Subset.rfl (Nat.primesBelow_mono hz₀_le_z'') hp_sdiff
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp_sdiff).1).2.pos
      have hwt_nn : 0 ≤ mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z) :=
        div_nonneg (mertensRough_pos z₀ p).le (mul_nonneg hp_pos.le hVz.le)
      exact mul_le_mul_of_nonneg_left
        (strip_one_sub_lower_div_le hC₃ hC₃_ge1 hK₀ hη hη_le hD hE_ge hz₀_ge1000 hz hZ_log
          hE_le hp_in_z hp_cube hIH) hwt_nn
    have h_lhs_eq :
        (∑ p ∈ strip, (1 / (p : ℝ)) * (mertensRough z₀ p - riBoxRoughMainLower (D / E p) E z₀ p)) /
            mertensRough z₀ z =
          ∑ p ∈ strip, (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z)) *
            (1 - riBoxRoughMainLower (D / E p) E z₀ p / mertensRough z₀ p) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hVp := (mertensRough_pos z₀ p).ne'
      field_simp [hVp, hVz.ne']
    rw [h_lhs_eq]
    calc ∑ p ∈ strip, (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z)) *
            (1 - riBoxRoughMainLower (D / E p) E z₀ p / mertensRough z₀ p)
        ≤ ∑ p ∈ strip, (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z)) * (100 * (4 + K₀)) :=
          Finset.sum_le_sum h1
      _ = (100 * (4 + K₀)) * ∑ p ∈ strip, mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (100 * (4 + K₀)) * (6 * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left h_strip_wt (by linarith)
      _ = 600 * (4 + K₀) * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) := by ring
  have h_drop_vp :
      riBoxRoughMainUpper D E z₀ z / mertensRough z₀ z - riPhiUpper σ ≤
        ((mertensRough z₀ z'' / mertensRough z₀ z) *
            (riBoxRoughMainUpper D E z₀ z'' / mertensRough z₀ z'') - riPhiUpper σ) +
          600 * (4 + K₀) * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) := by
    have h_eq :
        riBoxRoughMainUpper D E z₀ z / mertensRough z₀ z =
          (mertensRough z₀ z'' / mertensRough z₀ z) *
            (riBoxRoughMainUpper D E z₀ z'' / mertensRough z₀ z'') +
          (∑ p ∈ strip, (1 / (p : ℝ)) * (mertensRough z₀ p - riBoxRoughMainLower (D / E p) E z₀ p)) /
            mertensRough z₀ z -
          ∑ p ∈ strip, mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z) := by
      dsimp only [strip]
      rw [hcut, sub_div]
      have heq1 : (mertensRough z₀ z'' / mertensRough z₀ z) *
            (riBoxRoughMainUpper D E z₀ z'' / mertensRough z₀ z'') =
          riBoxRoughMainUpper D E z₀ z'' / mertensRough z₀ z := by
        field_simp [hVz''.ne', hVz.ne']
      have heq2 :
          (∑ p ∈ (z.primesBelow \ z''.primesBelow).filter (fun p ↦ (E p) ^ 3 < D),
              (1 / (p : ℝ)) * (mertensRough z₀ p - riBoxRoughMainLower (D / E p) E z₀ p)) /
              mertensRough z₀ z -
            ∑ p ∈ (z.primesBelow \ z''.primesBelow).filter (fun p ↦ (E p) ^ 3 < D),
              mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z) =
          - ((∑ p ∈ (z.primesBelow \ z''.primesBelow).filter (fun p ↦ (E p) ^ 3 < D),
              (1 / (p : ℝ)) * riBoxRoughMainLower (D / E p) E z₀ p) / mertensRough z₀ z) := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
      rw [add_sub_assoc, heq1, heq2]; ring
    have h_wt_nn : 0 ≤ ∑ p ∈ strip, mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z) := by
      refine Finset.sum_nonneg fun p hp ↦ ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1).2.pos
      exact div_nonneg (mertensRough_pos z₀ p).le (mul_nonneg hp_pos.le hVz.le)
    linarith
  have h_main_diff :
      (mertensRough z₀ z'' / mertensRough z₀ z) *
          (riBoxRoughMainUpper D E z₀ z'' / mertensRough z₀ z'') - riPhiUpper σ ≤
        M * (1 + 3 * c₀) * uPlus σ + 4 * r + 100 * (4 + K₀) * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) := by
    rcases eq_or_lt_of_le hz₀_le_z'' with hz''_eq | hz''_gt
    · have h_floor : ⌊D ^ (1 / (3 * (1 + η)))⌋₊ ≤ z₀ := max_eq_left_iff.mp hz''_eq.symm
      rw [← hz''_eq]
      exact deltaPlus_1_3_base hC₃ hC₃_ge1 hK₀ hM hr hη hD hE_ge hz₀_ge hz hZ_log hσ_lo hσ_hi h_floor
    · have hz''_gt' : z₀ < ⌊D ^ (1 / (3 * (1 + η)))⌋₊ := by
        by_contra hle
        have : z'' = z₀ := max_eq_left (not_lt.mp hle)
        omega
      have hz''_eq : z'' = ⌊D ^ (1 / (3 * (1 + η)))⌋₊ := max_eq_right_of_lt hz''_gt'
      have hz''_le' : ⌊D ^ (1 / (3 * (1 + η)))⌋₊ ≤ z := hz''_eq ▸ hz''_le_z
      have h_cut' : deltaPlus D η E z₀ ⌊D ^ (1 / (3 * (1 + η)))⌋₊ ≤
          M * uPlus (σBox D η ⌊D ^ (1 / (3 * (1 + η)))⌋₊) + r := hz''_eq ▸ h_cut
      rw [hz''_eq]
      exact deltaPlus_1_3_tail hC₃ hC₃_ge1 hK₀ hM hr hη hD hE_ge hz₀_ge hz hZ_log hE_D hσ_lo hσ_hi
        hz''_gt' hz''_le' h_cut'
  have hc₀_mul : 3 * C₃ / Real.log (z₀ : ℝ) = 3 * c₀ := by dsimp [c₀]; ring
  rw [hc₀_mul]
  calc deltaPlus D η E z₀ z
      = riBoxRoughMainUpper D E z₀ z / mertensRough z₀ z - riPhiUpper σ := rfl
    _ ≤ ((mertensRough z₀ z'' / mertensRough z₀ z) *
          (riBoxRoughMainUpper D E z₀ z'' / mertensRough z₀ z'') - riPhiUpper σ) +
          600 * (4 + K₀) * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) := h_drop_vp
    _ ≤ M * (1 + 3 * c₀) * uPlus σ + 4 * r +
          700 * (4 + K₀) * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) := by
        linarith only [h_main_diff]


/-! ### Section 4: Universal `O(1)` Barrier Bound (Step 1) -/

private lemma exp_four_le_55 : Real.exp 4 ≤ 55 := by
  have hexp1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  rw [he4]
  have hpow : (Real.exp 1) ^ 4 ≤ (272 / 100 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 4
  linarith [hpow, show (272 / 100 : ℝ) ^ 4 ≤ 55 by norm_num]

private lemma exp_three_le_21 : Real.exp 3 ≤ 21 := by
  have hexp1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  rw [he3]
  have hpow : (Real.exp 1) ^ 3 ≤ (272 / 100 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 3
  linarith [hpow, show (272 / 100 : ℝ) ^ 3 ≤ 21 by norm_num]

private lemma one_sub_riPhiLower_le_60_uMinus {s : ℝ} (hs : 2 ≤ s) :
    1 - riPhiLower s ≤ 60 * uMinus s := by
  rcases le_or_gt 4 s with hs4 | hs4
  · calc 1 - riPhiLower s
        ≤ 2 * Real.exp (-s) := riPhiLower_tail_le hs4
      _ ≤ 60 * Real.exp (-s) := mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
      _ = 60 * uMinus s := rfl
  · have h2_eq : riPhiLower 2 = -riDeltaL / 2 := by
      unfold riPhiLower; norm_num
    have hdL_hi : riDeltaL ≤ 47 / 1000 := riM_and_riDeltaL_bounds.2.2.2.1
    have h2_ge : -(1 / 40 : ℝ) ≤ riPhiLower 2 := by linarith
    have h_mono : riPhiLower 2 ≤ riPhiLower s :=
      riPhi_continuous_mono_and_range.2.2.2.2.1 (by simp : (2 : ℝ) ∈ Set.Ici 2) hs hs
    have h_lo : -(1 / 40 : ℝ) ≤ riPhiLower s := h2_ge.trans h_mono
    have hexp4_inv : (41 / 40 : ℝ) ≤ 60 * Real.exp (-4) := by
      have hmul : 1 = Real.exp 4 * Real.exp (-4) := by
        rw [← Real.exp_add]; norm_num
      have hle : Real.exp 4 * Real.exp (-4) ≤ 55 * Real.exp (-4) :=
        mul_le_mul_of_nonneg_right exp_four_le_55 (Real.exp_pos _).le
      linarith
    have hexp_s : Real.exp (-4) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
    calc 1 - riPhiLower s ≤ 41 / 40 := by linarith
      _ ≤ 60 * Real.exp (-4) := hexp4_inv
      _ ≤ 60 * Real.exp (-s) := mul_le_mul_of_nonneg_left hexp_s (by norm_num)
      _ = 60 * uMinus s := rfl

private lemma riPhiUpper_sub_one_le_180_uPlus {s : ℝ} (hs : 1 ≤ s) :
    riPhiUpper s - 1 ≤ 180 * uPlus s := by
  rcases lt_or_ge 4 s with hs4 | hs4
  · have h_tail := riPhiUpper_tail_le hs4
    have h_ge3 : ¬ s < 3 := by linarith
    unfold uPlus
    simp only [h_ge3, ↓reduceIte]
    linarith [(Real.exp_pos (-s)).le]
  · have h4 : riPhiUpper s ≤ 4 := riPhiUpper_le_four hs
    rcases lt_or_ge s 3 with hs3 | hs3
    · have hu_eq : uPlus s = 3 * Real.exp (-3) / s := by
        unfold uPlus; simp only [hs3, ↓reduceIte]; ring
      have hexp3_inv : (3 : ℝ) ≤ 90 * Real.exp (-3) := by
        have hmul : 1 = Real.exp 3 * Real.exp (-3) := by
          rw [← Real.exp_add]; norm_num
        have hle : Real.exp 3 * Real.exp (-3) ≤ 21 * Real.exp (-3) :=
          mul_le_mul_of_nonneg_right exp_three_le_21 (Real.exp_pos _).le
        linarith
      have h_u_ge : Real.exp (-3) ≤ uPlus s := by
        rw [hu_eq, le_div_iff₀ (by linarith)]
        nlinarith [(Real.exp_pos (-3)).le]
      linarith
    · have h_ge3 : ¬ s < 3 := by linarith
      unfold uPlus
      simp only [h_ge3, ↓reduceIte]
      have hexp4_inv : (3 : ℝ) ≤ 180 * Real.exp (-4) := by
        have hmul : 1 = Real.exp 4 * Real.exp (-4) := by
          rw [← Real.exp_add]; norm_num
        have hle : Real.exp 4 * Real.exp (-4) ≤ 55 * Real.exp (-4) :=
          mul_le_mul_of_nonneg_right exp_four_le_55 (Real.exp_pos _).le
        linarith
      have hexp_s : Real.exp (-4) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
      linarith

private lemma deltaPlus_ge_three_step
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_nn : 0 ≤ C₃) {M : ℝ} (hM : 0 ≤ M)
    {η D : ℝ} (hη : 0 < η) (hD : 1 ≤ D)
    {E : ℕ → ℝ} (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ z : ℕ} (hz₀ : 2 ≤ z₀) (hz : z₀ ≤ z)
    (hE_le : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ (p : ℝ) ^ (1 + η))
    (hE_D : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ D)
    (hσ : 3 ≤ σBox D η z)
    (h_sub : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
      deltaMinus (D / E p) η E z₀ p ≤ M * uMinus (σBox (D / E p) η p)) :
    deltaPlus D η E z₀ z ≤
      (60 + M) * ((91 / 100 : ℝ) + 20 * C₃ / Real.log (z : ℝ)) * uPlus (σBox D η z) := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlogz₀ : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hD_gt_1 : 1 < D := by
    unfold σBox at hσ
    have hlogD : 3 * ((1 + η) * Real.log (z : ℝ)) ≤ Real.log D :=
      (le_div_iff₀ (mul_pos (by linarith) hlogz)).mp hσ
    have : 0 < Real.log D := by nlinarith
    by_contra h1; push Not at h1
    have := Real.log_nonpos (by linarith) h1
    linarith
  set L := Real.log D / (1 + η)
  have hL_pos : 0 < L := div_pos (Real.log_pos hD_gt_1) (by linarith)
  set σ := σBox D η z
  have hσ_eq : σ = L / Real.log (z : ℝ) := by dsimp [σ, L]; unfold σBox; field_simp
  have hall := all_cube_lt_of_sigma_ge_three hD hη hz hE_le hσ
  have hrec := (riBoxRough_siftedCount_bounds_and_recursion hD hE_ge hz₀ hz hE_D).2.1
  rw [Finset.filter_true_of_mem hall] at hrec
  have hV_sdiff := sum_mertensRough_sdiff_eq (le_refl z₀) hz
  have hV0 : mertensRough z₀ z₀ = 1 := by simp [mertensRough]
  rw [hV0] at hV_sdiff
  have hVz := mertensRough_pos z₀ z
  have h_delta_eq :
      deltaPlus D η E z₀ z =
        (1 - riPhiUpper σ) +
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((1 - riPhiLower (σBox (D / E p) η p)) + deltaMinus (D / E p) η E z₀ p) := by
    have hsum1 :
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((1 - riPhiLower (σBox (D / E p) η p)) + deltaMinus (D / E p) η E z₀ p) =
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z)) *
              (1 - riBoxRoughMainLower (D / E p) E z₀ p / mertensRough z₀ p) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
      have hz₀p : z₀ ≤ p := by
        by_contra hlt; exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesBelow.mpr ⟨not_le.mp hlt, hp_mem.2⟩)
      have hratio : mertensProd p / ((p : ℝ) * mertensProd z) =
          mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z) := by
        calc mertensProd p / ((p : ℝ) * mertensProd z)
            = (mertensProd p / mertensProd z) / (p : ℝ) := by ring
          _ = (mertensRough z₀ p / mertensRough z₀ z) / (p : ℝ) := by
              rw [mertensRough_ratio_eq hz₀p hp_mem.1.le]
          _ = mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z) := by ring
      rw [hratio]
      unfold deltaMinus
      ring
    rw [hsum1]
    have hsum_split :
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z)) *
              (1 - riBoxRoughMainLower (D / E p) E z₀ p / mertensRough z₀ p) =
          (∑ p ∈ z.primesBelow \ z₀.primesBelow,
              mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z)) -
            (∑ p ∈ z.primesBelow \ z₀.primesBelow,
              (1 / (p : ℝ)) * riBoxRoughMainLower (D / E p) E z₀ p) / mertensRough z₀ z := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hVp := (mertensRough_pos z₀ p).ne'
      field_simp [hVp, hVz.ne']
    rw [hsum_split, hV_sdiff]
    unfold deltaPlus
    rw [hrec, sub_div]
    ring
  have h_term_le : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
      (1 - riPhiLower (σBox (D / E p) η p)) + deltaMinus (D / E p) η E z₀ p ≤
        (60 + M) * uMinus (L / Real.log (p : ℝ) - 1) := by
    intro p hp
    have hp_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.pos
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_mem.2.one_lt)
    have hEp_pos : 0 < E p := lt_of_lt_of_le hp_pos (hE_ge p hp_mem.2.pos)
    have hσ_step : L / Real.log (p : ℝ) - 1 ≤ σBox (D / E p) η p := by
      have h1 := σBox_step_ge (lt_of_lt_of_le zero_lt_one hD) hη hp_mem.2.two_le hEp_pos (hE_le p hp)
      have hL_div : L / Real.log (p : ℝ) = Real.log D / ((1 + η) * Real.log (p : ℝ)) := by
        dsimp [L]; field_simp
      linarith
    have h_Lp : 3 ≤ L / Real.log (p : ℝ) := by
      calc (3 : ℝ) ≤ σ := hσ
        _ = L / Real.log (z : ℝ) := hσ_eq
        _ ≤ L / Real.log (p : ℝ) :=
          div_le_div_of_nonneg_left hL_pos.le hlogp
            (Real.log_le_log hp_pos (by exact_mod_cast hp_mem.1.le))
    have h_σp_ge2 : 2 ≤ σBox (D / E p) η p := by linarith
    have h_phi : 1 - riPhiLower (σBox (D / E p) η p) ≤ 60 * uMinus (L / Real.log (p : ℝ) - 1) :=
      calc 1 - riPhiLower (σBox (D / E p) η p)
          ≤ 60 * uMinus (σBox (D / E p) η p) := one_sub_riPhiLower_le_60_uMinus h_σp_ge2
        _ ≤ 60 * uMinus (L / Real.log (p : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left (uMinus_anti hσ_step) (by norm_num)
    have h_dm : deltaMinus (D / E p) η E z₀ p ≤ M * uMinus (L / Real.log (p : ℝ) - 1) :=
      calc deltaMinus (D / E p) η E z₀ p
          ≤ M * uMinus (σBox (D / E p) η p) := h_sub p hp
        _ ≤ M * uMinus (L / Real.log (p : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left (uMinus_anti hσ_step) hM
    linarith
  have h_sum_le :
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) *
            ((1 - riPhiLower (σBox (D / E p) η p)) + deltaMinus (D / E p) η E z₀ p) ≤
        (60 + M) * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * uMinus (L / Real.log (p : ℝ) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hwt_nn : 0 ≤ mertensProd p / ((p : ℝ) * mertensProd z) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2.pos
      exact div_nonneg (mertensProd_pos p).le (mul_nonneg hp_pos.le (mertensProd_pos z).le)
    calc (mertensProd p / ((p : ℝ) * mertensProd z)) *
            ((1 - riPhiLower (σBox (D / E p) η p)) + deltaMinus (D / E p) η E z₀ p)
        ≤ (mertensProd p / ((p : ℝ) * mertensProd z)) *
            ((60 + M) * uMinus (L / Real.log (p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (h_term_le p hp) hwt_nn
      _ = (60 + M) * ((mertensProd p / ((p : ℝ) * mertensProd z)) *
            uMinus (L / Real.log (p : ℝ) - 1)) := by ring
  have hC₃_hi : ∀ w z' : ℕ, 2 ≤ w → w ≤ z' →
      mertensProd w / mertensProd z' ≤
        (Real.log (z' : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)) :=
    fun w z' hw hwz ↦ (hC₃ w z' hw hwz).2
  set g : ℝ → ℝ := fun t ↦ uMinus (t - 1)
  have hg_cont : ContinuousOn g (Set.Icc (L / Real.log (z : ℝ)) (L / Real.log (z₀ : ℝ))) :=
    (uMinus_cont.comp (continuous_id.sub continuous_const)).continuousOn
  have hg_anti : AntitoneOn g (Set.Icc (L / Real.log (z : ℝ)) (L / Real.log (z₀ : ℝ))) := by
    intro a _ b _ hab
    exact uMinus_anti (by linarith)
  have hg_nn : ∀ t ∈ Set.Icc (L / Real.log (z : ℝ)) (L / Real.log (z₀ : ℝ)), 0 ≤ g t :=
    fun t _ ↦ (uMinus_pos _).le
  have h_abel := abel_sdiff_antitone_upper hC₃_hi hC₃_nn hz₀ hz hL_pos hg_cont hg_anti hg_nn
  rw [← hσ_eq] at h_abel
  have hσ_le_σ₀ : σ ≤ L / Real.log (z₀ : ℝ) := by
    rw [hσ_eq]
    exact div_le_div_of_nonneg_left hL_pos.le hlogz₀ (Real.log_le_log hz₀_pos (by exact_mod_cast hz))
  have h_int1 : (1 / σ) * (∫ t in σ..(L / Real.log (z₀ : ℝ)), g t) ≤ (91 / 100 : ℝ) * uPlus σ :=
    uMinus_contract hσ hσ_le_σ₀
  have h_bd : (C₃ / Real.log (z : ℝ)) * g σ ≤ (3 * C₃ / Real.log (z : ℝ)) * uPlus σ := by
    have h1 : g σ ≤ 3 * uPlus σ := uMinus_sub_one_le_three_uPlus hσ
    have h2 : 0 ≤ C₃ / Real.log (z : ℝ) := div_nonneg hC₃_nn hlogz.le
    calc (C₃ / Real.log (z : ℝ)) * g σ
        ≤ (C₃ / Real.log (z : ℝ)) * (3 * uPlus σ) := mul_le_mul_of_nonneg_left h1 h2
      _ = (3 * C₃ / Real.log (z : ℝ)) * uPlus σ := by ring
  have h_int2 :
      (2 * C₃ / (σ * L)) * (∫ t in σ..(L / Real.log (z₀ : ℝ)), t * g t) ≤
        (17 * C₃ / Real.log (z : ℝ)) * uPlus σ := by
    have hmom : ∫ t in σ..(L / Real.log (z₀ : ℝ)), t * g t ≤ 10 * σ * uPlus σ :=
      uMinus_moment_le hσ hσ_le_σ₀
    have hσ_pos : 0 < σ := by linarith
    have hcoeff_nn : 0 ≤ 2 * C₃ / (σ * L) := div_nonneg (by linarith) (mul_pos hσ_pos hL_pos).le
    have h3log : 3 * Real.log (z : ℝ) ≤ L := by
      have : σ * Real.log (z : ℝ) = L := by rw [hσ_eq, div_mul_cancel₀ _ hlogz.ne']
      nlinarith
    have h_ratio : (2 * C₃ / (σ * L)) * (10 * σ) ≤ 17 * C₃ / Real.log (z : ℝ) := by
      have heq : (2 * C₃ / (σ * L)) * (10 * σ) = 20 * C₃ / L := by
        field_simp [hσ_pos.ne', hL_pos.ne']; ring
      rw [heq]
      calc 20 * C₃ / L ≤ 20 * C₃ / (3 * Real.log (z : ℝ)) :=
            div_le_div_of_nonneg_left (by linarith) (by linarith) h3log
        _ = (20 / 3 : ℝ) * C₃ / Real.log (z : ℝ) := by ring
        _ ≤ 17 * C₃ / Real.log (z : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hlogz.le
    calc (2 * C₃ / (σ * L)) * (∫ t in σ..(L / Real.log (z₀ : ℝ)), t * g t)
        ≤ (2 * C₃ / (σ * L)) * (10 * σ * uPlus σ) := mul_le_mul_of_nonneg_left hmom hcoeff_nn
      _ = ((2 * C₃ / (σ * L)) * (10 * σ)) * uPlus σ := by ring
      _ ≤ (17 * C₃ / Real.log (z : ℝ)) * uPlus σ :=
          mul_le_mul_of_nonneg_right h_ratio (uPlus_pos hσ_pos).le
  have h_sum_abel :
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * uMinus (L / Real.log (p : ℝ) - 1) ≤
        ((91 / 100 : ℝ) + 20 * C₃ / Real.log (z : ℝ)) * uPlus σ := by
    calc ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * g (L / Real.log (p : ℝ))
        ≤ (1 / σ) * (∫ t in σ..(L / Real.log (z₀ : ℝ)), g t) +
            (C₃ / Real.log (z : ℝ)) * g σ +
            (2 * C₃ / (σ * L)) * (∫ t in σ..(L / Real.log (z₀ : ℝ)), t * g t) := h_abel
      _ ≤ (91 / 100 : ℝ) * uPlus σ + (3 * C₃ / Real.log (z : ℝ)) * uPlus σ +
            (17 * C₃ / Real.log (z : ℝ)) * uPlus σ := by linarith
      _ = ((91 / 100 : ℝ) + 20 * C₃ / Real.log (z : ℝ)) * uPlus σ := by ring
  have h_phi_ge1 : 1 ≤ riPhiUpper σ := riPhi_continuous_mono_and_range.2.2.1 σ (by linarith)
  calc deltaPlus D η E z₀ z
      = (1 - riPhiUpper σ) +
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((1 - riPhiLower (σBox (D / E p) η p)) + deltaMinus (D / E p) η E z₀ p) := h_delta_eq
    _ ≤ 0 + (60 + M) * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * uMinus (L / Real.log (p : ℝ) - 1) := by
          linarith
    _ ≤ (60 + M) * (((91 / 100 : ℝ) + 20 * C₃ / Real.log (z : ℝ)) * uPlus σ) := by
          rw [zero_add]
          exact mul_le_mul_of_nonneg_left h_sum_abel (by linarith)
    _ = (60 + M) * ((91 / 100 : ℝ) + 20 * C₃ / Real.log (z : ℝ)) * uPlus σ := by ring

private lemma deltaMinus_ge_two_step
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_nn : 0 ≤ C₃) {M : ℝ} (hM : 0 ≤ M)
    {η D : ℝ} (hη : 0 < η) (hD : 1 ≤ D)
    {E : ℕ → ℝ} (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ z : ℕ} (hz₀ : 2 ≤ z₀) (hz : z₀ ≤ z)
    (hE_le : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ (p : ℝ) ^ (1 + η))
    (hE_D : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ D)
    (hσ : 2 ≤ σBox D η z)
    (h_sub : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
      deltaPlus (D / E p) η E z₀ p ≤ M * uPlus (σBox (D / E p) η p)) :
    deltaMinus D η E z₀ z ≤
      (180 + M) * ((91 / 100 : ℝ) + 35 * C₃ / Real.log (z : ℝ)) * uMinus (σBox D η z) := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlogz₀ : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hD_gt_1 : 1 < D := by
    unfold σBox at hσ
    have hlogD : 2 * ((1 + η) * Real.log (z : ℝ)) ≤ Real.log D :=
      (le_div_iff₀ (mul_pos (by linarith) hlogz)).mp hσ
    have : 0 < Real.log D := by nlinarith
    by_contra h1; push Not at h1
    have := Real.log_nonpos (by linarith) h1
    linarith
  set L := Real.log D / (1 + η)
  have hL_pos : 0 < L := div_pos (Real.log_pos hD_gt_1) (by linarith)
  set σ := σBox D η z
  have hσ_eq : σ = L / Real.log (z : ℝ) := by dsimp [σ, L]; unfold σBox; field_simp
  have hrec := (riBoxRough_siftedCount_bounds_and_recursion hD hE_ge hz₀ hz hE_D).2.2.1
  have hV_sdiff := sum_mertensRough_sdiff_eq (le_refl z₀) hz
  have hV0 : mertensRough z₀ z₀ = 1 := by simp [mertensRough]
  rw [hV0] at hV_sdiff
  have hVz := mertensRough_pos z₀ z
  have h_delta_eq :
      deltaMinus D η E z₀ z =
        (riPhiLower σ - 1) +
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((riPhiUpper (σBox (D / E p) η p) - 1) + deltaPlus (D / E p) η E z₀ p) := by
    have hsum1 :
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((riPhiUpper (σBox (D / E p) η p) - 1) + deltaPlus (D / E p) η E z₀ p) =
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z)) *
              (riBoxRoughMainUpper (D / E p) E z₀ p / mertensRough z₀ p - 1) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
      have hz₀p : z₀ ≤ p := by
        by_contra hlt; exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesBelow.mpr ⟨not_le.mp hlt, hp_mem.2⟩)
      have hratio : mertensProd p / ((p : ℝ) * mertensProd z) =
          mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z) := by
        calc mertensProd p / ((p : ℝ) * mertensProd z)
            = (mertensProd p / mertensProd z) / (p : ℝ) := by ring
          _ = (mertensRough z₀ p / mertensRough z₀ z) / (p : ℝ) := by
              rw [mertensRough_ratio_eq hz₀p hp_mem.1.le]
          _ = mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z) := by ring
      rw [hratio]
      unfold deltaPlus
      ring
    rw [hsum1]
    have hsum_split :
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z)) *
              (riBoxRoughMainUpper (D / E p) E z₀ p / mertensRough z₀ p - 1) =
          (∑ p ∈ z.primesBelow \ z₀.primesBelow,
              (1 / (p : ℝ)) * riBoxRoughMainUpper (D / E p) E z₀ p) / mertensRough z₀ z -
            (∑ p ∈ z.primesBelow \ z₀.primesBelow,
              mertensRough z₀ p / ((p : ℝ) * mertensRough z₀ z)) := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hVp := (mertensRough_pos z₀ p).ne'
      field_simp [hVp, hVz.ne']
    rw [hsum_split, hV_sdiff]
    unfold deltaMinus
    rw [hrec, sub_div]
    ring
  have h_term_le : ∀ p ∈ z.primesBelow \ z₀.primesBelow,
      (riPhiUpper (σBox (D / E p) η p) - 1) + deltaPlus (D / E p) η E z₀ p ≤
        (180 + M) * uPlus (L / Real.log (p : ℝ) - 1) := by
    intro p hp
    have hp_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.pos
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_mem.2.one_lt)
    have hEp_pos : 0 < E p := lt_of_lt_of_le hp_pos (hE_ge p hp_mem.2.pos)
    have hσ_step : L / Real.log (p : ℝ) - 1 ≤ σBox (D / E p) η p := by
      have h1 := σBox_step_ge (lt_of_lt_of_le zero_lt_one hD) hη hp_mem.2.two_le hEp_pos (hE_le p hp)
      have hL_div : L / Real.log (p : ℝ) = Real.log D / ((1 + η) * Real.log (p : ℝ)) := by
        dsimp [L]; field_simp
      linarith
    have h_Lp : 2 ≤ L / Real.log (p : ℝ) := by
      calc (2 : ℝ) ≤ σ := hσ
        _ = L / Real.log (z : ℝ) := hσ_eq
        _ ≤ L / Real.log (p : ℝ) :=
          div_le_div_of_nonneg_left hL_pos.le hlogp
            (Real.log_le_log hp_pos (by exact_mod_cast hp_mem.1.le))
    have h_Lp1_ge1 : 1 ≤ L / Real.log (p : ℝ) - 1 := by linarith
    have h_σp_ge1 : 1 ≤ σBox (D / E p) η p := by linarith
    have h_phi : riPhiUpper (σBox (D / E p) η p) - 1 ≤ 180 * uPlus (L / Real.log (p : ℝ) - 1) :=
      calc riPhiUpper (σBox (D / E p) η p) - 1
          ≤ 180 * uPlus (σBox (D / E p) η p) := riPhiUpper_sub_one_le_180_uPlus h_σp_ge1
        _ ≤ 180 * uPlus (L / Real.log (p : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left (uPlus_anti h_Lp1_ge1 h_σp_ge1 hσ_step) (by norm_num)
    have h_dp : deltaPlus (D / E p) η E z₀ p ≤ M * uPlus (L / Real.log (p : ℝ) - 1) :=
      calc deltaPlus (D / E p) η E z₀ p
          ≤ M * uPlus (σBox (D / E p) η p) := h_sub p hp
        _ ≤ M * uPlus (L / Real.log (p : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left (uPlus_anti h_Lp1_ge1 h_σp_ge1 hσ_step) hM
    linarith
  have h_sum_le :
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) *
            ((riPhiUpper (σBox (D / E p) η p) - 1) + deltaPlus (D / E p) η E z₀ p) ≤
        (180 + M) * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * uPlus (L / Real.log (p : ℝ) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hwt_nn : 0 ≤ mertensProd p / ((p : ℝ) * mertensProd z) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2.pos
      exact div_nonneg (mertensProd_pos p).le (mul_nonneg hp_pos.le (mertensProd_pos z).le)
    calc (mertensProd p / ((p : ℝ) * mertensProd z)) *
            ((riPhiUpper (σBox (D / E p) η p) - 1) + deltaPlus (D / E p) η E z₀ p)
        ≤ (mertensProd p / ((p : ℝ) * mertensProd z)) *
            ((180 + M) * uPlus (L / Real.log (p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (h_term_le p hp) hwt_nn
      _ = (180 + M) * ((mertensProd p / ((p : ℝ) * mertensProd z)) *
            uPlus (L / Real.log (p : ℝ) - 1)) := by ring
  have hC₃_hi : ∀ w z' : ℕ, 2 ≤ w → w ≤ z' →
      mertensProd w / mertensProd z' ≤
        (Real.log (z' : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)) :=
    fun w z' hw hwz ↦ (hC₃ w z' hw hwz).2
  set g : ℝ → ℝ := fun t ↦ uPlus (t - 1)
  have hg_cont : ContinuousOn g (Set.Icc (L / Real.log (z : ℝ)) (L / Real.log (z₀ : ℝ))) :=
    uPlus_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ show (1 : ℝ) ≤ t - 1 by
        have ht1 : σ ≤ t := hσ_eq.symm ▸ ht.1
        linarith
  have hg_anti : AntitoneOn g (Set.Icc (L / Real.log (z : ℝ)) (L / Real.log (z₀ : ℝ))) := by
    intro a ha b hb hab
    have ha_ge : σ ≤ a := hσ_eq.symm ▸ ha.1
    have hb_ge : σ ≤ b := hσ_eq.symm ▸ hb.1
    exact uPlus_anti (show (1 : ℝ) ≤ a - 1 by linarith)
      (show (1 : ℝ) ≤ b - 1 by linarith) (sub_le_sub_right hab 1)
  have hg_nn : ∀ t ∈ Set.Icc (L / Real.log (z : ℝ)) (L / Real.log (z₀ : ℝ)), 0 ≤ g t :=
    fun t ht ↦ (uPlus_pos (by have : σ ≤ t := hσ_eq.symm ▸ ht.1; linarith)).le
  have h_abel := abel_sdiff_antitone_upper hC₃_hi hC₃_nn hz₀ hz hL_pos hg_cont hg_anti hg_nn
  rw [← hσ_eq] at h_abel
  have hσ_le_σ₀ : σ ≤ L / Real.log (z₀ : ℝ) := by
    rw [hσ_eq]
    exact div_le_div_of_nonneg_left hL_pos.le hlogz₀ (Real.log_le_log hz₀_pos (by exact_mod_cast hz))
  have h_int1 : (1 / σ) * (∫ t in σ..(L / Real.log (z₀ : ℝ)), g t) ≤ (91 / 100 : ℝ) * uMinus σ :=
    uPlus_contract hσ hσ_le_σ₀
  have h_bd : (C₃ / Real.log (z : ℝ)) * g σ ≤ (5 * C₃ / Real.log (z : ℝ)) * uMinus σ := by
    have h1 : g σ ≤ 5 * uMinus σ := uPlus_sub_one_le_five_uMinus hσ
    have h2 : 0 ≤ C₃ / Real.log (z : ℝ) := div_nonneg hC₃_nn hlogz.le
    calc (C₃ / Real.log (z : ℝ)) * g σ
        ≤ (C₃ / Real.log (z : ℝ)) * (5 * uMinus σ) := mul_le_mul_of_nonneg_left h1 h2
      _ = (5 * C₃ / Real.log (z : ℝ)) * uMinus σ := by ring
  have h_int2 :
      (2 * C₃ / (σ * L)) * (∫ t in σ..(L / Real.log (z₀ : ℝ)), t * g t) ≤
        (30 * C₃ / Real.log (z : ℝ)) * uMinus σ := by
    have hmom : ∫ t in σ..(L / Real.log (z₀ : ℝ)), t * g t ≤ 30 * σ * uMinus σ :=
      uPlus_moment_le hσ hσ_le_σ₀
    have hσ_pos : 0 < σ := by linarith
    have hcoeff_nn : 0 ≤ 2 * C₃ / (σ * L) := div_nonneg (by linarith) (mul_pos hσ_pos hL_pos).le
    have h2log : 2 * Real.log (z : ℝ) ≤ L := by
      have : σ * Real.log (z : ℝ) = L := by rw [hσ_eq, div_mul_cancel₀ _ hlogz.ne']
      nlinarith
    have h_ratio : (2 * C₃ / (σ * L)) * (30 * σ) ≤ 30 * C₃ / Real.log (z : ℝ) := by
      have heq : (2 * C₃ / (σ * L)) * (30 * σ) = 60 * C₃ / L := by
        field_simp [hσ_pos.ne', hL_pos.ne']; ring
      rw [heq]
      calc 60 * C₃ / L ≤ 60 * C₃ / (2 * Real.log (z : ℝ)) :=
            div_le_div_of_nonneg_left (by linarith) (by linarith) h2log
        _ = 30 * C₃ / Real.log (z : ℝ) := by ring
    calc (2 * C₃ / (σ * L)) * (∫ t in σ..(L / Real.log (z₀ : ℝ)), t * g t)
        ≤ (2 * C₃ / (σ * L)) * (30 * σ * uMinus σ) := mul_le_mul_of_nonneg_left hmom hcoeff_nn
      _ = ((2 * C₃ / (σ * L)) * (30 * σ)) * uMinus σ := by ring
      _ ≤ (30 * C₃ / Real.log (z : ℝ)) * uMinus σ :=
          mul_le_mul_of_nonneg_right h_ratio (uMinus_pos σ).le
  have h_sum_abel :
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (mertensProd p / ((p : ℝ) * mertensProd z)) * uPlus (L / Real.log (p : ℝ) - 1) ≤
        ((91 / 100 : ℝ) + 35 * C₃ / Real.log (z : ℝ)) * uMinus σ := by
    calc ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * g (L / Real.log (p : ℝ))
        ≤ (1 / σ) * (∫ t in σ..(L / Real.log (z₀ : ℝ)), g t) +
            (C₃ / Real.log (z : ℝ)) * g σ +
            (2 * C₃ / (σ * L)) * (∫ t in σ..(L / Real.log (z₀ : ℝ)), t * g t) := h_abel
      _ ≤ (91 / 100 : ℝ) * uMinus σ + (5 * C₃ / Real.log (z : ℝ)) * uMinus σ +
            (30 * C₃ / Real.log (z : ℝ)) * uMinus σ := by linarith
      _ = ((91 / 100 : ℝ) + 35 * C₃ / Real.log (z : ℝ)) * uMinus σ := by ring
  have h_phi_le1 : riPhiLower σ ≤ 1 := riPhi_continuous_mono_and_range.2.2.2.2.2 σ (by linarith)
  calc deltaMinus D η E z₀ z
      = (riPhiLower σ - 1) +
          ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) *
              ((riPhiUpper (σBox (D / E p) η p) - 1) + deltaPlus (D / E p) η E z₀ p) := h_delta_eq
    _ ≤ 0 + (180 + M) * ∑ p ∈ z.primesBelow \ z₀.primesBelow,
            (mertensProd p / ((p : ℝ) * mertensProd z)) * uPlus (L / Real.log (p : ℝ) - 1) := by
          linarith
    _ ≤ (180 + M) * (((91 / 100 : ℝ) + 35 * C₃ / Real.log (z : ℝ)) * uMinus σ) := by
          rw [zero_add]
          exact mul_le_mul_of_nonneg_left h_sum_abel (by linarith)
    _ = (180 + M) * ((91 / 100 : ℝ) + 35 * C₃ / Real.log (z : ℝ)) * uMinus σ := by ring

private lemma step1_universal_bound
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_ge1 : 1 ≤ C₃) :
    let K₀ : ℝ := 5000
    ∃ (Z_univ : ℕ) (η_univ : ℝ), 10000 ≤ Z_univ ∧ 0 < η_univ ∧ η_univ ≤ 1 / 10 ∧
      ∀ (η : ℝ), 0 < η → η ≤ η_univ →
        ∀ (z₀ z : ℕ) (D : ℝ) (E : ℕ → ℝ),
          Z_univ ≤ z₀ → z₀ ≤ z → 1 ≤ D →
          (∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p) →
          (∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ (p : ℝ) ^ (1 + η)) →
          (∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ D) →
          (1 ≤ σBox D η z → deltaPlus D η E z₀ z ≤ K₀ * uPlus (σBox D η z)) ∧
          (2 ≤ σBox D η z → deltaMinus D η E z₀ z ≤ K₀ * uMinus (σBox D η z)) := by
  intro K₀
  set C_strip : ℝ := 700 * (4 + K₀)
  set Z_univ : ℕ := Nat.ceil (Real.exp (14 * 10 ^ 7 * C_strip * C₃)) + 10000
  set η_univ : ℝ := min (1 / 10 : ℝ) (1 / (10 ^ 7 * C_strip))
  have hZ_ge : 10000 ≤ Z_univ := by omega
  have hC_strip_pos : 0 < C_strip := by dsimp [C_strip, K₀]; norm_num
  have hη_pos : 0 < η_univ :=
    lt_min (by norm_num) (div_pos zero_lt_one (mul_pos (by norm_num) hC_strip_pos))
  have hη_le : η_univ ≤ 1 / 10 := min_le_left _ _
  refine ⟨Z_univ, η_univ, hZ_ge, hη_pos, hη_le, ?_⟩
  intro η hη hη_u z₀ z D E hz₀ hz hD hE_ge hE_le hE_D
  have hC₃_nn : 0 ≤ C₃ := by linarith
  have hη_10 : η ≤ 1 / 10 := hη_u.trans hη_le
  have hη_strip : η ≤ 1 / (10 ^ 7 * C_strip) := hη_u.trans (min_le_right _ _)
  have h_logZ : 14 * 10 ^ 7 * C_strip * C₃ ≤ Real.log (z₀ : ℝ) := by
    have h_exp : Real.exp (14 * 10 ^ 7 * C_strip * C₃) ≤ (Z_univ : ℝ) := by
      have hc := Nat.le_ceil (Real.exp (14 * 10 ^ 7 * C_strip * C₃))
      have h1 : (Nat.ceil (Real.exp (14 * 10 ^ 7 * C_strip * C₃)) : ℝ) ≤ (Z_univ : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (Real.exp (14 * 10 ^ 7 * C_strip * C₃)) ≤ Z_univ)
      linarith
    have h_Z_le_z₀ : (Z_univ : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast hz₀
    calc 14 * 10 ^ 7 * C_strip * C₃
        = Real.log (Real.exp (14 * 10 ^ 7 * C_strip * C₃)) := (Real.log_exp _).symm
      _ ≤ Real.log (z₀ : ℝ) :=
          Real.log_le_log (Real.exp_pos _) (h_exp.trans h_Z_le_z₀)
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have h_err_tiny : C_strip * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) ≤ 1 / 10 ^ 6 := by
    have h_8c : (8 * C₃ + 6) / Real.log (z₀ : ℝ) ≤ 14 * C₃ / Real.log (z₀ : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hC₃_ge1]) hlogz₀_pos.le
    have h_c_bound : 14 * C₃ / Real.log (z₀ : ℝ) ≤ 1 / (10 ^ 7 * C_strip) := by
      calc 14 * C₃ / Real.log (z₀ : ℝ)
          ≤ 14 * C₃ / (14 * 10 ^ 7 * C_strip * C₃) :=
            div_le_div_of_nonneg_left (by linarith only [hC₃_ge1])
              (mul_pos (mul_pos (by norm_num) hC_strip_pos) (by linarith only [hC₃_ge1])) h_logZ
        _ = 1 / (10 ^ 7 * C_strip) := by
            field_simp [(by linarith only [hC₃_ge1] : C₃ ≠ 0), hC_strip_pos.ne']
    have h_eta_prod : C_strip * η ≤ 1 / 10 ^ 7 := by
      have := mul_le_mul_of_nonneg_left hη_strip hC_strip_pos.le
      calc C_strip * η ≤ C_strip * (1 / (10 ^ 7 * C_strip)) := this
        _ = 1 / 10 ^ 7 := by field_simp [hC_strip_pos.ne']
    have h_c_prod : C_strip * ((8 * C₃ + 6) / Real.log (z₀ : ℝ)) ≤ 1 / 10 ^ 7 := by
      have := mul_le_mul_of_nonneg_left (h_8c.trans h_c_bound) hC_strip_pos.le
      calc C_strip * ((8 * C₃ + 6) / Real.log (z₀ : ℝ))
          ≤ C_strip * (1 / (10 ^ 7 * C_strip)) := this
        _ = 1 / 10 ^ 7 := by field_simp [hC_strip_pos.ne']
    linarith only [h_eta_prod, h_c_prod, show (1 / 10 ^ 7 : ℝ) + 1 / 10 ^ 7 ≤ 1 / 10 ^ 6 by norm_num]
  have hz₀_ge2000 : 2000 ≤ z₀ := by omega
  have hz₀_2 : 2 ≤ z₀ := by omega
  have hc₀_tiny : C₃ / Real.log (z₀ : ℝ) ≤ 1 / 10 ^ 8 := by
    rw [div_le_iff₀ hlogz₀_pos]
    have hC_ge1 : (1 : ℝ) ≤ C_strip := by dsimp [C_strip, K₀]; norm_num
    nlinarith only [h_logZ, hC_ge1, hC₃_nn]
  have h_strong : ∀ w : ℕ, ∀ (D' : ℝ), 1 ≤ D' → z₀ ≤ w →
      (∀ p ∈ w.primesBelow \ z₀.primesBelow, E p ≤ (p : ℝ) ^ (1 + η)) →
      (∀ p ∈ w.primesBelow \ z₀.primesBelow, E p ≤ D') →
      (1 ≤ σBox D' η w → deltaPlus D' η E z₀ w ≤ K₀ * uPlus (σBox D' η w)) ∧
      (2 ≤ σBox D' η w → deltaMinus D' η E z₀ w ≤ K₀ * uMinus (σBox D' η w)) := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro D' hD' hzw hE_le' hE_D'
      have hsub_ge2 : ∀ p ∈ w.primesBelow \ z₀.primesBelow, 2 ≤ σBox D' η w →
          deltaPlus (D' / E p) η E z₀ p ≤ K₀ * uPlus (σBox (D' / E p) η p) := by
        intro p hp hσw2
        have hp_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
        have hp_lt_w : p < w := hp_mem.1
        have hz₀_le_p : z₀ ≤ p := by
          by_contra hlt
          exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesBelow.mpr ⟨not_le.mp hlt, hp_mem.2⟩)
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.pos
        have hEp_pos : 0 < E p := lt_of_lt_of_le hp_pos (hE_ge p hp_mem.2.pos)
        obtain ⟨hEq_div, hEp_le_D'⟩ :=
          all_Ep_le_D_div_Ep_of_sigma_ge_two hD' hη hE_ge hz₀_2 hp hE_le' hσw2
        have hD'_sub : 1 ≤ D' / E p := (one_le_div hEp_pos).mpr hEp_le_D'
        have hE_le_p : ∀ q ∈ p.primesBelow \ z₀.primesBelow, E q ≤ (q : ℝ) ^ (1 + η) :=
          fun q hq ↦ hE_le' q (Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hp_lt_w.le) Subset.rfl hq)
        have hσ_p : 1 ≤ σBox (D' / E p) η p := by
          have h1 := σBox_step_ge (lt_of_lt_of_le zero_lt_one hD') hη hp_mem.2.two_le hEp_pos (hE_le' p hp)
          have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_mem.2.one_lt)
          have hlogw : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < w))
          have hσ_mono : σBox D' η w ≤ Real.log D' / ((1 + η) * Real.log (p : ℝ)) := by
            unfold σBox
            refine div_le_div_of_nonneg_left ?_ (mul_pos (by linarith) hlogp)
              (mul_le_mul_of_nonneg_left (Real.log_le_log hp_pos (by exact_mod_cast hp_lt_w.le)) (by linarith))
            exact Real.log_nonneg hD'
          linarith
        exact (ih p hp_lt_w (D' / E p) hD'_sub hz₀_le_p hE_le_p hEq_div).1 hσ_p
      have hsub_ge3 : ∀ p ∈ w.primesBelow \ z₀.primesBelow, 3 ≤ σBox D' η w →
          deltaMinus (D' / E p) η E z₀ p ≤ K₀ * uMinus (σBox (D' / E p) η p) := by
        intro p hp hσw3
        have hp_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
        have hp_lt_w : p < w := hp_mem.1
        have hz₀_le_p : z₀ ≤ p := by
          by_contra hlt
          exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesBelow.mpr ⟨not_le.mp hlt, hp_mem.2⟩)
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.pos
        have hEp_pos : 0 < E p := lt_of_lt_of_le hp_pos (hE_ge p hp_mem.2.pos)
        obtain ⟨hEq_div, hEp_le_D'⟩ :=
          all_Ep_le_D_div_Ep_of_sigma_ge_two hD' hη hE_ge hz₀_2 hp hE_le' (by linarith)
        have hD'_sub : 1 ≤ D' / E p := (one_le_div hEp_pos).mpr hEp_le_D'
        have hE_le_p : ∀ q ∈ p.primesBelow \ z₀.primesBelow, E q ≤ (q : ℝ) ^ (1 + η) :=
          fun q hq ↦ hE_le' q (Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hp_lt_w.le) Subset.rfl hq)
        have hσ_p : 2 ≤ σBox (D' / E p) η p := by
          have h1 := σBox_step_ge (lt_of_lt_of_le zero_lt_one hD') hη hp_mem.2.two_le hEp_pos (hE_le' p hp)
          have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_mem.2.one_lt)
          have hσ_mono : σBox D' η w ≤ Real.log D' / ((1 + η) * Real.log (p : ℝ)) := by
            unfold σBox
            refine div_le_div_of_nonneg_left (Real.log_nonneg hD') (mul_pos (by linarith) hlogp)
              (mul_le_mul_of_nonneg_left (Real.log_le_log hp_pos (by exact_mod_cast hp_lt_w.le)) (by linarith))
          linarith
        exact (ih p hp_lt_w (D' / E p) hD'_sub hz₀_le_p hE_le_p hEq_div).2 hσ_p
      have h_ge3_fn : ∀ {u : ℕ}, z₀ ≤ u → u ≤ w →
          (∀ p ∈ u.primesBelow \ z₀.primesBelow, E p ≤ D') →
          3 ≤ σBox D' η u →
          deltaPlus D' η E z₀ u ≤ 4900 * uPlus (σBox D' η u) := by
        intro u hzu huw hE_D_u hσu3
        rcases eq_or_lt_of_le hzu with h_eq | _h_gt
        · subst h_eq
          exact (deltaPlus_z0_le hD' hE_ge hz₀_2 (by linarith)).trans
            (mul_nonneg (by norm_num) (uPlus_pos (by linarith)).le)
        · have hE_le_u : ∀ p ∈ u.primesBelow \ z₀.primesBelow, E p ≤ (p : ℝ) ^ (1 + η) :=
            fun p hp ↦ hE_le' p (Finset.sdiff_subset_sdiff (Nat.primesBelow_mono huw) Subset.rfl hp)
          have h_sub_u : ∀ p ∈ u.primesBelow \ z₀.primesBelow,
              deltaMinus (D' / E p) η E z₀ p ≤ K₀ * uMinus (σBox (D' / E p) η p) := by
            intro p hp
            have hp_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
            have hp_lt_u : p < u := hp_mem.1
            have hp_lt_w : p < w := lt_of_lt_of_le hp_lt_u huw
            have hz₀_le_p : z₀ ≤ p := by
              by_contra hlt
              exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesBelow.mpr ⟨not_le.mp hlt, hp_mem.2⟩)
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.pos
            have hEp_pos : 0 < E p := lt_of_lt_of_le hp_pos (hE_ge p hp_mem.2.pos)
            obtain ⟨hEq_div, hEp_le_D'⟩ :=
              all_Ep_le_D_div_Ep_of_sigma_ge_two hD' hη hE_ge hz₀_2 hp hE_le_u (by linarith)
            have hD'_sub : 1 ≤ D' / E p := (one_le_div hEp_pos).mpr hEp_le_D'
            have hE_le_p : ∀ q ∈ p.primesBelow \ z₀.primesBelow, E q ≤ (q : ℝ) ^ (1 + η) :=
              fun q hq ↦ hE_le_u q (Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hp_lt_u.le) Subset.rfl hq)
            have hσ_p : 2 ≤ σBox (D' / E p) η p := by
              have h1 := σBox_step_ge (lt_of_lt_of_le zero_lt_one hD') hη hp_mem.2.two_le hEp_pos (hE_le_u p hp)
              have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_mem.2.one_lt)
              have hσ_mono : σBox D' η u ≤ Real.log D' / ((1 + η) * Real.log (p : ℝ)) := by
                unfold σBox
                refine div_le_div_of_nonneg_left (Real.log_nonneg hD') (mul_pos (by linarith) hlogp)
                  (mul_le_mul_of_nonneg_left (Real.log_le_log hp_pos (by exact_mod_cast hp_lt_u.le)) (by linarith))
              linarith
            exact (ih p hp_lt_w (D' / E p) hD'_sub hz₀_le_p hE_le_p hEq_div).2 hσ_p
          have h_step := deltaPlus_ge_three_step hC₃ hC₃_nn (show (0 : ℝ) ≤ K₀ by dsimp [K₀]; norm_num)
            hη hD' hE_ge hz₀_2 hzu hE_le_u hE_D_u hσu3 h_sub_u
          have hlog_u : Real.log (z₀ : ℝ) ≤ Real.log (u : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < z₀)) (by exact_mod_cast hzu)
          have hcu : C₃ / Real.log (u : ℝ) ≤ 1 / 10 ^ 8 := by
            calc C₃ / Real.log (u : ℝ) ≤ C₃ / Real.log (z₀ : ℝ) :=
                  div_le_div_of_nonneg_left hC₃_nn hlogz₀_pos hlog_u
              _ ≤ 1 / 10 ^ 8 := hc₀_tiny
          have hcoeff : (60 + K₀) * ((91 / 100 : ℝ) + 20 * C₃ / Real.log (u : ℝ)) ≤ 4900 := by
            have : 20 * C₃ / Real.log (u : ℝ) ≤ 20 * (1 / 10 ^ 8 : ℝ) := by
              calc 20 * C₃ / Real.log (u : ℝ) = 20 * (C₃ / Real.log (u : ℝ)) := by ring
                _ ≤ 20 * (1 / 10 ^ 8 : ℝ) := mul_le_mul_of_nonneg_left hcu (by norm_num)
            dsimp [K₀] at *
            linarith
          exact h_step.trans (mul_le_mul_of_nonneg_right hcoeff (uPlus_pos (by linarith)).le)
      refine ⟨?_, ?_⟩
      · intro hσw1
        rcases le_or_gt 3 (σBox D' η w) with hσw3 | hσw_lt3
        · exact (h_ge3_fn hzw le_rfl hE_D' hσw3).trans
            (mul_le_mul_of_nonneg_right (by dsimp [K₀]; norm_num) (uPlus_pos (by linarith)).le)
        · have hz₀_100 : 100 ≤ z₀ := by omega
          have hc₀_8 : C₃ / Real.log (z₀ : ℝ) ≤ 1 / 8 := by linarith
          obtain ⟨hz''_le_w, _⟩ :=
            extra_strip_measure_le hC₃ hC₃_ge1 hη hη_10 hD' hE_ge hz₀_100 hzw hc₀_8 hσw1 hσw_lt3
          set z'' := max z₀ ⌊D' ^ (1 / (3 * (1 + η)))⌋₊
          have h_cut : deltaPlus D' η E z₀ z'' ≤ 4900 * uPlus (σBox D' η z'') + 0 := by
            rcases eq_or_lt_of_le (le_max_left z₀ ⌊D' ^ (1 / (3 * (1 + η)))⌋₊) with h_eq | h_gt
            · have hz''_eq_z0 : z'' = z₀ := h_eq.symm
              rw [hz''_eq_z0]
              have hσz₀_1 : 1 ≤ σBox D' η z₀ := by
                have := σBox_antitone_z hD' hη.le hz₀_2 hzw
                linarith only [this, hσw1]
              exact (deltaPlus_z0_le hD' hE_ge hz₀_2 hσz₀_1).trans
                (by linarith [(uPlus_pos (by linarith)).le])
            · have hz''_eq : z'' = ⌊D' ^ (1 / (3 * (1 + η)))⌋₊ := max_eq_right_of_lt (by omega)
              have hσz''_ge3 : 3 ≤ σBox D' η z'' := by
                have hz''_pos : (0 : ℝ) < (z'' : ℝ) := by exact_mod_cast (by omega : 0 < z'')
                have hlogz'' : 0 < Real.log (z'' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z''))
                have h_le_rpow : (z'' : ℝ) ≤ D' ^ (1 / (3 * (1 + η))) := by
                  rw [hz''_eq]
                  exact Nat.floor_le (Real.rpow_nonneg (by linarith) _)
                have hlog_le : Real.log (z'' : ℝ) ≤ Real.log D' / (3 * (1 + η)) := by
                  have h1 := Real.log_le_log hz''_pos h_le_rpow
                  rw [Real.log_rpow (by linarith)] at h1
                  linarith [h1, show 1 / (3 * (1 + η)) * Real.log D' = Real.log D' / (3 * (1 + η)) by ring]
                unfold σBox
                rw [le_div_iff₀ (mul_pos (by linarith) hlogz'')]
                have hmul := (le_div_iff₀ (by positivity : 0 < 3 * (1 + η))).mp hlog_le
                linarith [hmul, show Real.log (z'' : ℝ) * (3 * (1 + η)) = 3 * ((1 + η) * Real.log (z'' : ℝ)) by ring]
              have hE_D_z'' : ∀ p ∈ z''.primesBelow \ z₀.primesBelow, E p ≤ D' :=
                fun p hp ↦ hE_D' p (Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hz''_le_w) Subset.rfl hp)
              have := h_ge3_fn (le_max_left _ _) hz''_le_w hE_D_z'' hσz''_ge3
              linarith
          have hIH_1_3 : ∀ v : ℕ, v < w → ∀ (D'' : ℝ), 1 ≤ D'' → z₀ ≤ v →
              (∀ r ∈ v.primesBelow \ z₀.primesBelow, E r ≤ D'') →
              (3 ≤ σBox D'' η v → deltaPlus D'' η E z₀ v ≤ K₀ * uPlus (σBox D'' η v)) ∧
              (1 ≤ σBox D'' η v → σBox D'' η v < 3 →
                deltaPlus D'' η E z₀ v ≤ K₀ * uPlus (σBox D'' η v)) := by
            intro v hv D'' hD'' hzv hE_D''
            have hE_le_v : ∀ r ∈ v.primesBelow \ z₀.primesBelow, E r ≤ (r : ℝ) ^ (1 + η) :=
              fun r hr ↦ hE_le' r (Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hv.le) Subset.rfl hr)
            have hres := (ih v hv D'' hD'' hzv hE_le_v hE_D'').1
            exact ⟨fun h3 ↦ hres (by linarith), fun h1 _ ↦ hres h1⟩
          have h13 := deltaPlus_1_3_step hC₃ hC₃_ge1 (show (1 : ℝ) ≤ K₀ by dsimp [K₀]; norm_num)
            (by norm_num) le_rfl hη hη_10 hD' hE_ge hz₀_ge2000 hzw (by linarith)
            hE_le' hE_D' hσw1 hσw_lt3 h_cut hIH_1_3
          have hu_lb : (1 / 21 : ℝ) ≤ uPlus (σBox D' η w) := by
            have hu_eq : uPlus (σBox D' η w) = 3 * Real.exp (-3) / σBox D' η w := by
              unfold uPlus; simp only [hσw_lt3, ↓reduceIte]; ring
            have hexp3_inv : (1 : ℝ) ≤ 21 * Real.exp (-3) := by
              have hmul : 1 = Real.exp 3 * Real.exp (-3) := by rw [← Real.exp_add]; norm_num
              have hle : Real.exp 3 * Real.exp (-3) ≤ 21 * Real.exp (-3) :=
                mul_le_mul_of_nonneg_right exp_three_le_21 (Real.exp_pos _).le
              linarith
            rw [hu_eq, le_div_iff₀ (by linarith)]
            nlinarith only [hσw_lt3, hexp3_inv]
          have hc3 : 4900 * (1 + 3 * C₃ / Real.log (z₀ : ℝ)) ≤ 4950 := by
            have h_tiny_1000 : (1 / 10 ^ 8 : ℝ) ≤ 1 / 1000 := by norm_num
            have h_div_3 : 3 * C₃ / Real.log (z₀ : ℝ) ≤ 3 / 1000 := by
              calc 3 * C₃ / Real.log (z₀ : ℝ) = 3 * (C₃ / Real.log (z₀ : ℝ)) := by ring
                _ ≤ 3 * (1 / 10 ^ 8 : ℝ) := mul_le_mul_of_nonneg_left hc₀_tiny (by norm_num)
                _ ≤ 3 / 1000 := by linarith only [h_tiny_1000]
            linarith only [h_div_3]
          have h_main_1 : 4900 * (1 + 3 * C₃ / Real.log (z₀ : ℝ)) * uPlus (σBox D' η w) ≤
              4950 * uPlus (σBox D' η w) :=
            mul_le_mul_of_nonneg_right hc3 (uPlus_pos (by linarith)).le
          have h_err_u : 700 * (4 + K₀) * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) ≤
              50 * uPlus (σBox D' η w) := by
            have h16 : (1 / 10 ^ 6 : ℝ) ≤ 50 * (1 / 21 : ℝ) := by norm_num
            change C_strip * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) ≤ 50 * uPlus (σBox D' η w)
            linarith only [h_err_tiny, hu_lb, h16]
          have hK₀_eq : (4950 : ℝ) + 50 = K₀ := by dsimp [K₀]; norm_num
          linarith only [h13, h_main_1, h_err_u, hK₀_eq]
      · intro hσw2
        rcases eq_or_lt_of_le hzw with h_eq | _h_gt
        · subst h_eq
          exact (deltaMinus_z0_le hD' hE_ge hz₀_2 hσw2).trans
            (mul_nonneg (by dsimp [K₀]; norm_num) (uMinus_pos _).le)
        · have h_step := deltaMinus_ge_two_step hC₃ hC₃_nn (show (0 : ℝ) ≤ K₀ by dsimp [K₀]; norm_num)
            hη hD' hE_ge hz₀_2 hzw hE_le' hE_D' hσw2 (fun p hp ↦ hsub_ge2 p hp hσw2)
          have hlog_w : Real.log (z₀ : ℝ) ≤ Real.log (w : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < z₀)) (by exact_mod_cast hzw)
          have hcw : C₃ / Real.log (w : ℝ) ≤ 1 / 10 ^ 8 := by
            calc C₃ / Real.log (w : ℝ) ≤ C₃ / Real.log (z₀ : ℝ) :=
                  div_le_div_of_nonneg_left hC₃_nn hlogz₀_pos hlog_w
              _ ≤ 1 / 10 ^ 8 := hc₀_tiny
          have hcoeff : (180 + K₀) * ((91 / 100 : ℝ) + 35 * C₃ / Real.log (w : ℝ)) ≤ K₀ := by
            have h_tiny_1000 : (1 / 10 ^ 8 : ℝ) ≤ 1 / 1000 := by norm_num
            have h35 : 35 * C₃ / Real.log (w : ℝ) ≤ 35 / 1000 := by
              calc 35 * C₃ / Real.log (w : ℝ) = 35 * (C₃ / Real.log (w : ℝ)) := by ring
                _ ≤ 35 * (1 / 10 ^ 8 : ℝ) := mul_le_mul_of_nonneg_left hcw (by norm_num)
                _ ≤ 35 / 1000 := by linarith only [h_tiny_1000]
            have hK₀_val : K₀ = 5000 := rfl
            nlinarith only [h35, hK₀_val]
          exact h_step.trans (mul_le_mul_of_nonneg_right hcoeff (uMinus_pos _).le)
  exact h_strong z D hD hz hE_le hE_D

/-! ### Section 5: Finite Induction (`N` Contraction Steps) & Main Theorem -/

private lemma step2_choose_N {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 5000 * (96 / 100 : ℝ) ^ N * 3 ≤ ε / 4 := by
  have h_pow : ∀ n : ℕ, 1 + (n : ℝ) / 24 ≤ (100 / 96 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      push_cast
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have heq : (100 / 96 : ℝ) ^ (n + 1) = (100 / 96 : ℝ) ^ n * (1 + 1 / 24) := by ring
      rw [heq]
      nlinarith only [ih, hn]
  refine ⟨Nat.ceil (24 * 4 * 15000 / ε) + 1, ?_⟩
  set N := Nat.ceil (24 * 4 * 15000 / ε) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge : 24 * 4 * 15000 / ε ≤ (N : ℝ) := by
    have hc := Nat.le_ceil (24 * 4 * 15000 / ε)
    have hle : (Nat.ceil (24 * 4 * 15000 / ε) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (24 * 4 * 15000 / ε) ≤ N)
    linarith only [hc, hle]
  have h_inv_pow : (96 / 100 : ℝ) ^ N ≤ 24 / (N : ℝ) := by
    have hpow := h_pow N
    have h1 : (N : ℝ) / 24 ≤ (100 / 96 : ℝ) ^ N := by linarith only [hpow]
    have h_pos_pow : 0 < (100 / 96 : ℝ) ^ N := by positivity
    have h2 : (96 / 100 : ℝ) ^ N = 1 / (100 / 96 : ℝ) ^ N := by
      rw [one_div, ← inv_pow]; norm_num
    rw [h2]
    calc 1 / (100 / 96 : ℝ) ^ N ≤ 1 / ((N : ℝ) / 24) :=
          one_div_le_one_div_of_le (div_pos hN_pos (by norm_num)) h1
      _ = 24 / (N : ℝ) := by ring
  calc 5000 * (96 / 100 : ℝ) ^ N * 3
      ≤ 5000 * (24 / (N : ℝ)) * 3 := by nlinarith only [h_inv_pow]
    _ = (24 * 15000 : ℝ) / (N : ℝ) := by ring
    _ ≤ (24 * 15000 : ℝ) / (24 * 4 * 15000 / ε) :=
        div_le_div_of_nonneg_left (by norm_num) (div_pos (by norm_num) hε) hN_ge
    _ = ε / 4 := by field_simp [hε.ne']

private lemma step2_choose_S_cut {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ S_cut : ℕ, 24 ≤ S_cut ∧
      5000 * Real.exp (-((S_cut : ℝ) - 18)) ≤
        ε / (100 * (12 * ((S_cut : ℝ) + 1)) ^ (N + 1)) := by
  set fact : ℝ := ((N + 2).factorial : ℝ)
  have hfact_pos : 0 < fact := Nat.cast_pos.mpr (Nat.factorial_pos (N + 2))
  set m : ℕ := max 7 (Nat.ceil (5000 * fact * 100 * (48 : ℝ) ^ (N + 1) / ε) + 1)
  have hm_ge7 : 7 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set S_cut : ℕ := 18 + m
  refine ⟨S_cut, by omega, ?_⟩
  have h_sub : (S_cut : ℝ) - 18 = (m : ℝ) := by
    have : (S_cut : ℝ) = 18 + (m : ℝ) := by exact_mod_cast rfl
    linarith only [this]
  rw [h_sub]
  have h_S_le_4m : 12 * ((S_cut : ℝ) + 1) ≤ 48 * (m : ℝ) := by
    have hS : (S_cut : ℝ) + 1 = (m : ℝ) + 19 := by
      have : (S_cut : ℝ) = 18 + (m : ℝ) := by exact_mod_cast rfl
      linarith only [this]
    have hm7 : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge7
    linarith only [hS, hm7]
  have h_den_le : 100 * (12 * ((S_cut : ℝ) + 1)) ^ (N + 1) ≤
      100 * (48 : ℝ) ^ (N + 1) * (m : ℝ) ^ (N + 1) := by
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 12 * ((S_cut : ℝ) + 1)) h_S_le_4m (N + 1)
    rw [mul_pow, mul_pow] at hpow
    calc 100 * (12 * ((S_cut : ℝ) + 1)) ^ (N + 1)
        = 100 * ((12 : ℝ) ^ (N + 1) * ((S_cut : ℝ) + 1) ^ (N + 1)) := by rw [mul_pow]
      _ ≤ 100 * ((48 : ℝ) ^ (N + 1) * (m : ℝ) ^ (N + 1)) := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = 100 * (48 : ℝ) ^ (N + 1) * (m : ℝ) ^ (N + 1) := by ring
  have h_exp_le : Real.exp (-(m : ℝ)) ≤ fact / (m : ℝ) ^ (N + 2) := by
    have h1 := Real.pow_div_factorial_le_exp (x := (m : ℝ)) hm_pos.le (N + 2)
    change (m : ℝ) ^ (N + 2) / fact ≤ Real.exp (m : ℝ) at h1
    have hexp_neg : Real.exp (-(m : ℝ)) = 1 / Real.exp (m : ℝ) := by
      rw [Real.exp_neg, one_div]
    rw [hexp_neg]
    calc 1 / Real.exp (m : ℝ)
        ≤ 1 / ((m : ℝ) ^ (N + 2) / fact) :=
          one_div_le_one_div_of_le (div_pos (pow_pos hm_pos _) hfact_pos) h1
      _ = fact / (m : ℝ) ^ (N + 2) := by field_simp [hfact_pos.ne', hm_pos.ne']
  have hm_ge_ceil : 5000 * fact * 100 * (48 : ℝ) ^ (N + 1) / ε ≤ (m : ℝ) := by
    have hc := Nat.le_ceil (5000 * fact * 100 * (48 : ℝ) ^ (N + 1) / ε)
    have hm_nat : Nat.ceil (5000 * fact * 100 * (48 : ℝ) ^ (N + 1) / ε) ≤ m :=
      le_trans (Nat.le_succ _) (le_max_right 7 _)
    have hle : (Nat.ceil (5000 * fact * 100 * (48 : ℝ) ^ (N + 1) / ε) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hm_nat
    exact hc.trans hle
  have hm_mul : 5000 * fact * 100 * (48 : ℝ) ^ (N + 1) ≤ ε * (m : ℝ) := by
    have := (div_le_iff₀ hε).mp hm_ge_ceil
    linarith only [this]
  have h_mid : 5000 * fact / (m : ℝ) ^ (N + 2) ≤
      ε / (100 * (48 : ℝ) ^ (N + 1) * (m : ℝ) ^ (N + 1)) := by
    rw [div_le_div_iff₀ (pow_pos hm_pos _) (by positivity)]
    calc (5000 * fact) * (100 * (48 : ℝ) ^ (N + 1) * (m : ℝ) ^ (N + 1))
        = (5000 * fact * 100 * (48 : ℝ) ^ (N + 1)) * (m : ℝ) ^ (N + 1) := by ring
      _ ≤ (ε * (m : ℝ)) * (m : ℝ) ^ (N + 1) :=
          mul_le_mul_of_nonneg_right hm_mul (pow_nonneg hm_pos.le _)
      _ = ε * (m : ℝ) ^ (N + 2) := by rw [pow_succ']; ring
  calc 5000 * Real.exp (-(m : ℝ))
      ≤ 5000 * (fact / (m : ℝ) ^ (N + 2)) := mul_le_mul_of_nonneg_left h_exp_le (by norm_num)
    _ = 5000 * fact / (m : ℝ) ^ (N + 2) := by ring
    _ ≤ ε / (100 * (48 : ℝ) ^ (N + 1) * (m : ℝ) ^ (N + 1)) := h_mid
    _ ≤ ε / (100 * (12 * ((S_cut : ℝ) + 1)) ^ (N + 1)) :=
        div_le_div_of_nonneg_left hε.le (by positivity) h_den_le

private lemma step2_cut_point_bounds
    {η D : ℝ} (hη : 0 < η) (hη_10 : η ≤ 1 / 10) (hD : 1 ≤ D)
    {S_cut : ℕ} (hS_cut : 24 ≤ S_cut) {z₀ w : ℕ}
    (hz₀_ge2000 : 2000 ≤ z₀) (hz₀_ge_Scut : S_cut ≤ z₀) (hz₀_w : z₀ ≤ w)
    (hD_req : 4 * ((S_cut : ℝ) + 1) * Real.log (z₀ : ℝ) ≤ Real.log D)
    (hσw_lt : σBox D η w < (S_cut : ℝ) - 18) :
    let z' := max z₀ ⌊D ^ (1 / ((1 + η) * (S_cut : ℝ)))⌋₊
    z₀ < z' ∧ z' ≤ w ∧ (S_cut : ℝ) ≤ σBox D η z' ∧ σBox D η z' ≤ (S_cut : ℝ) + 1 := by
  intro z'
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hlogz₀ : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hScut_pos : (0 : ℝ) < (S_cut : ℝ) := by exact_mod_cast (by omega : 0 < S_cut)
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  set X : ℝ := D ^ (1 / ((1 + η) * (S_cut : ℝ)))
  have h_logX_ge : 2 * Real.log (z₀ : ℝ) ≤ Real.log X := by
    rw [Real.log_rpow hD_pos]
    have h_2den : 2 * ((1 + η) * (S_cut : ℝ)) ≤ 4 * ((S_cut : ℝ) + 1) := by
      nlinarith only [hη_10, hScut_pos]
    have h1 : 2 * ((1 + η) * (S_cut : ℝ)) * Real.log (z₀ : ℝ) ≤ Real.log D :=
      (mul_le_mul_of_nonneg_right h_2den hlogz₀.le).trans hD_req
    rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos (by linarith) hScut_pos)]
    linarith only [h1]
  have h_X_ge : (z₀ : ℝ) + 1 ≤ X := by
    have hz₀_2 : (z₀ : ℝ) + 1 ≤ (z₀ : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast (by omega : 2 ≤ z₀)
      nlinarith only [this]
    have h_rpow_le : (z₀ : ℝ) ^ 2 ≤ X := by
      rw [← Real.log_le_log_iff (pow_pos hz₀_pos 2) (Real.rpow_pos_of_pos hD_pos _), Real.log_pow]
      push_cast
      exact h_logX_ge
    linarith only [hz₀_2, h_rpow_le]
  have hz₀_lt_floor : z₀ < ⌊X⌋₊ := by
    by_contra hle
    have h_nat : ⌊X⌋₊ ≤ z₀ := not_lt.mp hle
    have h_real : (⌊X⌋₊ : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast h_nat
    have h_lt := Nat.lt_floor_add_one X
    linarith only [h_X_ge, h_real, h_lt]
  have hz'_eq : z' = ⌊X⌋₊ := max_eq_right_of_lt hz₀_lt_floor
  have hz₀_lt_z' : z₀ < z' := hz'_eq ▸ hz₀_lt_floor
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hlogw : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < w))
  have hX_lt_w : X < (w : ℝ) := by
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hD_pos _) hw_pos, Real.log_rpow hD_pos]
    have hσ_lt' : Real.log D / ((1 + η) * Real.log (w : ℝ)) < (S_cut : ℝ) := by
      have h1 : σBox D η w = Real.log D / ((1 + η) * Real.log (w : ℝ)) := rfl
      linarith only [h1, hσw_lt]
    have hmul := (div_lt_iff₀ (mul_pos (by linarith) hlogw)).mp hσ_lt'
    rw [one_div_mul_eq_div, div_lt_iff₀ (mul_pos (by linarith) hScut_pos)]
    linarith only [hmul]
  have hz'_le_w : z' ≤ w := by
    rw [hz'_eq]
    have hle : (⌊X⌋₊ : ℝ) ≤ (w : ℝ) := (Nat.floor_le (Real.rpow_nonneg hD_pos.le _)).trans hX_lt_w.le
    exact_mod_cast hle
  have hz'_pos : (0 : ℝ) < (z' : ℝ) := by exact_mod_cast (by omega : 0 < z')
  have hlogz' : 0 < Real.log (z' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z'))
  have h_sig_ge : (S_cut : ℝ) ≤ σBox D η z' := by
    have h1 : Real.log (z' : ℝ) ≤ Real.log X :=
      Real.log_le_log hz'_pos (hz'_eq ▸ Nat.floor_le (Real.rpow_nonneg hD_pos.le _))
    rw [Real.log_rpow hD_pos, one_div_mul_eq_div] at h1
    have h2 := (le_div_iff₀ (mul_pos (by linarith) hScut_pos)).mp h1
    unfold σBox
    rw [le_div_iff₀ (mul_pos (by linarith) hlogz')]
    linarith only [h2]
  have h_sig_le : σBox D η z' ≤ (S_cut : ℝ) + 1 := by
    have h_X_lt_succ : X < (z' : ℝ) + 1 := by
      rw [hz'_eq]; exact Nat.lt_floor_add_one X
    have h_logX_lt : Real.log X ≤ Real.log ((z' : ℝ) + 1) :=
      Real.log_le_log (Real.rpow_pos_of_pos hD_pos _) h_X_lt_succ.le
    have h_ratio := log_succ_ratio_le (by omega : 2000 ≤ z')
    have h_logz'_ge1 : 1 ≤ Real.log (z' : ℝ) := by
      have h1 : (1 : ℝ) < Real.log 3 := by linarith only [Real.log_three_gt_d9]
      have h2 : Real.log 3 ≤ Real.log (z' : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ z'))
      linarith only [h1, h2]
    have hz'_ge_Scut : (S_cut : ℝ) ≤ (z' : ℝ) * Real.log (z' : ℝ) := by
      have h_le : (S_cut : ℝ) ≤ (z' : ℝ) := by exact_mod_cast (by omega : S_cut ≤ z')
      nlinarith only [h_le, h_logz'_ge1, hScut_pos]
    have h_inv_le : 1 / ((z' : ℝ) * Real.log (z' : ℝ)) ≤ 1 / (S_cut : ℝ) :=
      one_div_le_one_div_of_le hScut_pos hz'_ge_Scut
    have h_ratio_le : Real.log ((z' : ℝ) + 1) / Real.log (z' : ℝ) ≤ 1 + 1 / (S_cut : ℝ) :=
      h_ratio.trans (by linarith only [h_inv_le])
    have h_sig_eq : σBox D η z' = (S_cut : ℝ) * (Real.log X / Real.log (z' : ℝ)) := by
      unfold σBox; rw [Real.log_rpow hD_pos]; field_simp [hScut_pos.ne', hlogz'.ne']
    rw [h_sig_eq]
    calc (S_cut : ℝ) * (Real.log X / Real.log (z' : ℝ))
        ≤ (S_cut : ℝ) * (Real.log ((z' : ℝ) + 1) / Real.log (z' : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h_logX_lt hlogz'.le) hScut_pos.le
      _ ≤ (S_cut : ℝ) * (1 + 1 / (S_cut : ℝ)) :=
          mul_le_mul_of_nonneg_left h_ratio_le hScut_pos.le
      _ = (S_cut : ℝ) + 1 := by field_simp [hScut_pos.ne']
  exact ⟨hz₀_lt_z', hz'_le_w, h_sig_ge, h_sig_le⟩

private lemma step2_finite_induction
    {C₃ : ℝ} (hC₃ : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 - C₃ / Real.log (w : ℝ)) ≤
        mertensProd w / mertensProd z ∧
      mertensProd w / mertensProd z ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + C₃ / Real.log (w : ℝ)))
    (hC₃_ge1 : 1 ≤ C₃) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    let K₀ : ℝ := 5000
    ∃ (S_cut Z₀ : ℕ) (η₀ : ℝ),
      24 ≤ S_cut ∧ 10000 ≤ Z₀ ∧ S_cut ≤ Z₀ ∧ 0 < η₀ ∧ η₀ ≤ 1 / 10 ∧
      let S_up : ℝ := (S_cut : ℝ) + 1
      let r_base : ℝ := ε / (100 * (12 * S_up) ^ (N + 1))
      (∀ (n : ℕ) (η : ℝ), 0 < η → η ≤ η₀ →
        ∀ (z₀ z : ℕ) (D : ℝ) (E : ℕ → ℝ),
          Z₀ ≤ z₀ → z₀ ≤ z → 1 ≤ D →
          (∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p) →
          (∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ (p : ℝ) ^ (1 + η)) →
          (∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ D) →
          (4 * S_up * (2 : ℝ) ^ n) * Real.log (z₀ : ℝ) ≤ Real.log D →
          (1 ≤ σBox D η z →
            deltaPlus D η E z₀ z ≤
              (K₀ * (96 / 100 : ℝ) ^ n) * uPlus (σBox D η z) + (12 * S_up) ^ n * r_base) ∧
          (2 ≤ σBox D η z →
            deltaMinus D η E z₀ z ≤
              (K₀ * (96 / 100 : ℝ) ^ n) * uMinus (σBox D η z) + (12 * S_up) ^ n * r_base)) := by
  intro K₀
  obtain ⟨Z_univ, η_univ, hZ_u, hη_u_pos, hη_u_le, h_univ⟩ :=
    step1_universal_bound hC₃ hC₃_ge1
  obtain ⟨S_cut, hS_cut, h_tail_exp⟩ := step2_choose_S_cut hε N
  set S_up : ℝ := (S_cut : ℝ) + 1
  set r_base : ℝ := ε / (100 * (12 * S_up) ^ (N + 1))
  have hS_up_ge25 : 25 ≤ S_up := by
    have : (24 : ℝ) ≤ (S_cut : ℝ) := by exact_mod_cast hS_cut
    dsimp [S_up]; linarith only [this]
  have hS_up_ge1 : 1 ≤ S_up := by linarith only [hS_up_ge25]
  have hr_base_pos : 0 < r_base := by dsimp [r_base]; positivity
  set C_strip : ℝ := 700 * (4 + K₀)
  have hC_strip_pos : 0 < C_strip := by dsimp [C_strip, K₀]; norm_num
  set A_log : ℝ :=
    max (4000 * C₃)
      (max (30 * (S_up + 1) ^ 2 * C₃ / r_base) (2 * C_strip * 14 * C₃ / r_base))
  set Z₀ : ℕ := max Z_univ (max S_cut (Nat.ceil (Real.exp A_log) + 1))
  set η₀ : ℝ := min η_univ (r_base / (2 * C_strip))
  have hZ₀_u : Z_univ ≤ Z₀ := le_max_left _ _
  have hZ₀_10000 : 10000 ≤ Z₀ := le_trans hZ_u hZ₀_u
  have hZ₀_Scut : S_cut ≤ Z₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hη₀_pos : 0 < η₀ := lt_min hη_u_pos (div_pos hr_base_pos (by linarith only [hC_strip_pos]))
  have hη₀_u : η₀ ≤ η_univ := min_le_left _ _
  have hη₀_10 : η₀ ≤ 1 / 10 := hη₀_u.trans hη_u_le
  refine ⟨S_cut, Z₀, η₀, hS_cut, hZ₀_10000, hZ₀_Scut, hη₀_pos, hη₀_10, ?_⟩
  intro _ _ n
  induction n with
  | zero =>
    intro η hη hη_le z₀ z D E hz₀ hz hD hE_ge hE_le hE_D _hD_req
    have h_base := h_univ η hη (hη_le.trans hη₀_u) z₀ z D E (hZ₀_u.trans hz₀) hz hD hE_ge hE_le hE_D
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · have h_dp := h_base.1 h1
      calc deltaPlus D η E z₀ z ≤ K₀ * uPlus (σBox D η z) := h_dp
        _ ≤ (K₀ * (96 / 100 : ℝ) ^ 0) * uPlus (σBox D η z) + (12 * S_up) ^ 0 * r_base := by
            simp only [pow_zero, mul_one, one_mul]
            exact le_add_of_nonneg_right hr_base_pos.le
    · have h_dm := h_base.2 h2
      calc deltaMinus D η E z₀ z ≤ K₀ * uMinus (σBox D η z) := h_dm
        _ ≤ (K₀ * (96 / 100 : ℝ) ^ 0) * uMinus (σBox D η z) + (12 * S_up) ^ 0 * r_base := by
            simp only [pow_zero, mul_one, one_mul]
            exact le_add_of_nonneg_right hr_base_pos.le
  | succ n ih =>
    intro η hη hη_le z₀ z D E hz₀ hz hD hE_ge hE_le hE_D hD_req
    change (4 * S_up * (2 : ℝ) ^ (n + 1)) * Real.log (z₀ : ℝ) ≤ Real.log D at hD_req
    set M := K₀ * (96 / 100 : ℝ) ^ n
    set r := (12 * S_up) ^ n * r_base
    have hM_nn : 0 ≤ M := by dsimp [M, K₀]; positivity
    have hr_nn : 0 ≤ r := by dsimp [r]; positivity
    have hr_base_le_r : r_base ≤ r := by
      dsimp [r]
      have h12 : 1 ≤ 12 * S_up := by linarith only [hS_up_ge25]
      exact le_mul_of_one_le_left hr_base_pos.le (one_le_pow₀ h12)
    have hC₃_nn : 0 ≤ C₃ := by linarith only [hC₃_ge1]
    have hz₀_ge_u : Z_univ ≤ z₀ := hZ₀_u.trans hz₀
    have hz₀_ge_Scut : S_cut ≤ z₀ := hZ₀_Scut.trans hz₀
    have hz₀_ge2000 : 2000 ≤ z₀ := by omega
    have hz₀_ge10000 : 10000 ≤ z₀ := by omega
    have hz₀_2 : 2 ≤ z₀ := by omega
    have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
    have h_logZ : A_log ≤ Real.log (z₀ : ℝ) := by
      have h_exp : Real.exp A_log ≤ (Z₀ : ℝ) := by
        have hc := Nat.le_ceil (Real.exp A_log)
        have h1 : (Nat.ceil (Real.exp A_log) : ℝ) ≤ (Z₀ : ℝ) := by
          exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        linarith only [hc, h1]
      have hZ_z₀ : (Z₀ : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast hz₀
      calc A_log = Real.log (Real.exp A_log) := (Real.log_exp _).symm
        _ ≤ Real.log (z₀ : ℝ) := Real.log_le_log (Real.exp_pos _) (h_exp.trans hZ_z₀)
    have hc₀_4000 : C₃ / Real.log (z₀ : ℝ) ≤ 1 / 4000 := by
      have h1 : 4000 * C₃ ≤ Real.log (z₀ : ℝ) := (le_max_left _ _).trans h_logZ
      rw [div_le_iff₀ hlogz₀_pos]
      linarith only [h1]
    have hc₀_16 : C₃ / Real.log (z₀ : ℝ) ≤ 1 / 16 := by linarith only [hc₀_4000]
    have hc_err_le : ∀ {z' : ℕ}, z₀ ≤ z' →
        30 * (S_up + 1) ^ 2 * (C₃ / Real.log (z' : ℝ)) ≤ r_base := by
      intro z' hz'
      have hlogz' : Real.log (z₀ : ℝ) ≤ Real.log (z' : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < z₀)) (by exact_mod_cast hz')
      have hA2 : 30 * (S_up + 1) ^ 2 * C₃ / r_base ≤ Real.log (z₀ : ℝ) :=
        (le_trans (le_max_left _ _) (le_max_right _ _)).trans h_logZ
      have h_num_pos : 0 < 30 * (S_up + 1) ^ 2 * C₃ :=
        mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith only [hS_up_ge1])))
          (by linarith only [hC₃_ge1])
      calc 30 * (S_up + 1) ^ 2 * (C₃ / Real.log (z' : ℝ))
          ≤ 30 * (S_up + 1) ^ 2 * (C₃ / Real.log (z₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC₃_nn hlogz₀_pos hlogz')
              (by positivity)
        _ = (30 * (S_up + 1) ^ 2 * C₃) / Real.log (z₀ : ℝ) := by ring
        _ ≤ (30 * (S_up + 1) ^ 2 * C₃) / (30 * (S_up + 1) ^ 2 * C₃ / r_base) :=
            div_le_div_of_nonneg_left h_num_pos.le (div_pos h_num_pos hr_base_pos) hA2
        _ = r_base := by field_simp [h_num_pos.ne', hr_base_pos.ne']
    have h_strip_err : 700 * (4 + K₀) * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) ≤ r_base := by
      have hη_r : C_strip * η ≤ r_base / 2 := by
        have h1 : η ≤ r_base / (2 * C_strip) := hη_le.trans (min_le_right _ _)
        calc C_strip * η ≤ C_strip * (r_base / (2 * C_strip)) := mul_le_mul_of_nonneg_left h1 hC_strip_pos.le
          _ = r_base / 2 := by field_simp [hC_strip_pos.ne']
      have hA3 : 2 * C_strip * 14 * C₃ / r_base ≤ Real.log (z₀ : ℝ) :=
        (le_trans (le_max_right _ _) (le_max_right _ _)).trans h_logZ
      have hc_r : C_strip * ((8 * C₃ + 6) / Real.log (z₀ : ℝ)) ≤ r_base / 2 := by
        have h8 : (8 * C₃ + 6) / Real.log (z₀ : ℝ) ≤ 14 * C₃ / Real.log (z₀ : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hC₃_ge1]) hlogz₀_pos.le
        have h_den_pos : 0 < 2 * C_strip * 14 * C₃ / r_base := by positivity
        calc C_strip * ((8 * C₃ + 6) / Real.log (z₀ : ℝ))
            ≤ C_strip * (14 * C₃ / Real.log (z₀ : ℝ)) := mul_le_mul_of_nonneg_left h8 hC_strip_pos.le
          _ = (C_strip * 14 * C₃) / Real.log (z₀ : ℝ) := by ring
          _ ≤ (C_strip * 14 * C₃) / (2 * C_strip * 14 * C₃ / r_base) :=
              div_le_div_of_nonneg_left (by positivity) h_den_pos hA3
          _ = r_base / 2 := by field_simp [hC_strip_pos.ne', (by linarith only [hC₃_ge1] : C₃ ≠ 0), hr_base_pos.ne']
      change C_strip * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) ≤ r_base
      linarith only [hη_r, hc_r]
    have h_step_3 : ∀ {w : ℕ}, z₀ ≤ w → w ≤ z → 3 ≤ σBox D η w →
        deltaPlus D η E z₀ w ≤ (93 / 100 : ℝ) * M * uPlus (σBox D η w) + (5 / 2 : ℝ) * S_up * r := by
      intro w hzw hwz hσw3
      have hE_le_w : ∀ p ∈ w.primesBelow \ z₀.primesBelow, E p ≤ (p : ℝ) ^ (1 + η) :=
        fun p hp ↦ hE_le p (Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hwz) Subset.rfl hp)
      have hE_D_w : ∀ p ∈ w.primesBelow \ z₀.primesBelow, E p ≤ D :=
        fun p hp ↦ hE_D p (Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hwz) Subset.rfl hp)
      rcases le_or_gt ((S_cut : ℝ) - 18) (σBox D η w) with h_big | h_small
      · have h_univ_w := (h_univ η hη (hη_le.trans hη₀_u) z₀ w D E hz₀_ge_u hzw hD hE_ge hE_le_w hE_D_w).1
          (by linarith only [hσw3])
        have hu_eq : uPlus (σBox D η w) = Real.exp (-(σBox D η w)) := by
          have : ¬ σBox D η w < 3 := by linarith only [hσw3]
          unfold uPlus; simp only [this, ↓reduceIte]
        have hexp_le : Real.exp (-(σBox D η w)) ≤ Real.exp (-((S_cut : ℝ) - 18)) :=
          Real.exp_le_exp.mpr (by linarith only [h_big])
        have h_u_le : K₀ * uPlus (σBox D η w) ≤ r_base := by
          rw [hu_eq]
          exact (mul_le_mul_of_nonneg_left hexp_le (by dsimp [K₀]; norm_num)).trans h_tail_exp
        have h_r_le : r_base ≤ (5 / 2 : ℝ) * S_up * r := by
          nlinarith only [hr_base_le_r, hr_base_pos, hS_up_ge1]
        have h_M_nn : 0 ≤ (93 / 100 : ℝ) * M * uPlus (σBox D η w) :=
          mul_nonneg (mul_nonneg (by norm_num) hM_nn) (uPlus_pos (by linarith only [hσw3])).le
        linarith only [h_univ_w, h_u_le, h_r_le, h_M_nn]
      · have hD_req4 : 4 * ((S_cut : ℝ) + 1) * Real.log (z₀ : ℝ) ≤ Real.log D := by
          have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
          have h4_le : 4 * S_up ≤ 4 * S_up * (2 : ℝ) ^ (n + 1) :=
            le_mul_of_one_le_right (by linarith only [hS_up_ge1]) hpow1
          change 4 * S_up * Real.log (z₀ : ℝ) ≤ Real.log D
          exact (mul_le_mul_of_nonneg_right h4_le hlogz₀_pos.le).trans hD_req
        obtain ⟨hz₀_lt_z', hz'_le_w, hσ'_lo, hσ'_hi⟩ :=
          step2_cut_point_bounds hη (hη_le.trans hη₀_10) hD hS_cut hz₀_ge2000 hz₀_ge_Scut hzw hD_req4 h_small
        set z' := max z₀ ⌊D ^ (1 / ((1 + η) * (S_cut : ℝ)))⌋₊
        have hz'_le_z : z' ≤ z := hz'_le_w.trans hwz
        have hE_le_z' : ∀ p ∈ z'.primesBelow \ z₀.primesBelow, E p ≤ (p : ℝ) ^ (1 + η) :=
          fun p hp ↦ hE_le p (Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hz'_le_z) Subset.rfl hp)
        have hE_D_z' : ∀ p ∈ z'.primesBelow \ z₀.primesBelow, E p ≤ D :=
          fun p hp ↦ hE_D p (Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hz'_le_z) Subset.rfl hp)
        have hD_req_n : (4 * S_up * (2 : ℝ) ^ n) * Real.log (z₀ : ℝ) ≤ Real.log D := by
          have hle : 4 * S_up * (2 : ℝ) ^ n ≤ 4 * S_up * (2 : ℝ) ^ (n + 1) := by
            rw [pow_succ]; nlinarith only [hS_up_ge1, (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
          exact (mul_le_mul_of_nonneg_right hle hlogz₀_pos.le).trans hD_req
        have hz'_1 : 1 ≤ σBox D η z' := by
          have : (24 : ℝ) ≤ (S_cut : ℝ) := by exact_mod_cast hS_cut
          linarith only [this, hσ'_lo]
        have hz'_hi : deltaPlus D η E z₀ z' ≤ M * uPlus (σBox D η z') + r :=
          (ih η hη hη_le z₀ z' D E hz₀ hz₀_lt_z'.le hD hE_ge hE_le_z' hE_D_z' hD_req_n).1 hz'_1
        have h_tail : ∀ p ∈ w.primesBelow \ z'.primesBelow,
            deltaMinus (D / E p) η E z₀ p ≤ M * uMinus (σBox (D / E p) η p) + r := by
          intro p hp
          have hp_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
          have hp_lt_w : p < w := hp_mem.1
          have hz'_le_p : z' ≤ p := by
            by_contra hlt
            exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesBelow.mpr ⟨not_le.mp hlt, hp_mem.2⟩)
          have hz₀_le_p : z₀ ≤ p := hz₀_lt_z'.le.trans hz'_le_p
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.pos
          have hEp_pos : 0 < E p := lt_of_lt_of_le hp_pos (hE_ge p hp_mem.2.pos)
          have hp_in_w : p ∈ w.primesBelow \ z₀.primesBelow :=
            Finset.sdiff_subset_sdiff Subset.rfl (Nat.primesBelow_mono hz₀_lt_z'.le) hp
          obtain ⟨hEq_div, hEp_le_D⟩ :=
            all_Ep_le_D_div_Ep_of_sigma_ge_two hD hη hE_ge hz₀_2 hp_in_w hE_le_w (by linarith only [hσw3])
          have hD_sub : 1 ≤ D / E p := (one_le_div hEp_pos).mpr hEp_le_D
          have hE_le_p : ∀ q ∈ p.primesBelow \ z₀.primesBelow, E q ≤ (q : ℝ) ^ (1 + η) :=
            fun q hq ↦ hE_le q (Finset.sdiff_subset_sdiff (Nat.primesBelow_mono (hp_lt_w.le.trans hwz)) Subset.rfl hq)
          have h_log_half : (1 / 2 : ℝ) * Real.log D ≤ Real.log (D / E p) := by
            have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD
            rw [Real.log_div hD_pos.ne' hEp_pos.ne']
            have h_Ep_log : Real.log (E p) ≤ (1 + η) * Real.log (p : ℝ) := by
              have h1 := Real.log_le_log hEp_pos (hE_le_w p hp_in_w)
              rwa [Real.log_rpow hp_pos] at h1
            have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
            have hlogw : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < w))
            have h_w_log : (1 + η) * Real.log (w : ℝ) ≤ (1 / 3 : ℝ) * Real.log D := by
              unfold σBox at hσw3
              have := (le_div_iff₀ (mul_pos (by linarith only [hη]) hlogw)).mp hσw3
              linarith only [this]
            have h_p_le_w : Real.log (p : ℝ) ≤ Real.log (w : ℝ) :=
              Real.log_le_log hp_pos (by exact_mod_cast hp_lt_w.le)
            have h_eta_nn : 0 ≤ 1 + η := by linarith only [hη]
            have h13 : (1 + η) * Real.log (p : ℝ) ≤ (1 / 3 : ℝ) * Real.log D :=
              (mul_le_mul_of_nonneg_left h_p_le_w h_eta_nn).trans h_w_log
            have h_logD_nn : 0 ≤ Real.log D := Real.log_nonneg hD
            linarith only [h_Ep_log, h13, h_logD_nn]
          have hD_sub_req : (4 * S_up * (2 : ℝ) ^ n) * Real.log (z₀ : ℝ) ≤ Real.log (D / E p) := by
            have heq : (4 * S_up * (2 : ℝ) ^ (n + 1)) * Real.log (z₀ : ℝ) =
                2 * ((4 * S_up * (2 : ℝ) ^ n) * Real.log (z₀ : ℝ)) := by
              rw [pow_succ]; ring
            linarith only [hD_req, heq, h_log_half]
          have hσ_p : 2 ≤ σBox (D / E p) η p := by
            have h1 := σBox_step_ge (lt_of_lt_of_le zero_lt_one hD) hη hp_mem.2.two_le hEp_pos (hE_le_w p hp_in_w)
            have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_mem.2.one_lt)
            have hσ_mono : σBox D η w ≤ Real.log D / ((1 + η) * Real.log (p : ℝ)) := by
              unfold σBox
              refine div_le_div_of_nonneg_left (Real.log_nonneg hD) (mul_pos (by linarith only [hη]) hlogp)
                (mul_le_mul_of_nonneg_left (Real.log_le_log hp_pos (by exact_mod_cast hp_lt_w.le)) (by linarith only [hη]))
            linarith only [h1, hσ_mono, hσw3]
          exact (ih η hη hη_le z₀ p (D / E p) E hz₀ hz₀_le_p hD_sub hE_ge hE_le_p hEq_div hD_sub_req).2 hσ_p
        have h_gap : σBox D η w + 18 ≤ σBox D η z' := by
          have : (24 : ℝ) ≤ (S_cut : ℝ) := by exact_mod_cast hS_cut
          linarith only [h_small, hσ'_lo, this]
        have hz'_ge3 : 3 ≤ z' := by omega
        have hc'_4000 : C₃ / Real.log (z' : ℝ) ≤ 1 / 4000 := by
          have hlogz' : Real.log (z₀ : ℝ) ≤ Real.log (z' : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < z₀)) (by exact_mod_cast hz₀_lt_z'.le)
          exact (div_le_div_of_nonneg_left hC₃_nn hlogz₀_pos hlogz').trans hc₀_4000
        have hc'_16 : C₃ / Real.log (z' : ℝ) ≤ 1 / 16 := by linarith only [hc'_4000]
        have h_cut := deltaPlus_cut_step hC₃ hC₃_ge1 hM_nn hr_nn hS_up_ge1 hη hD hE_ge
          hz₀_2 hz₀_lt_z'.le hz'_ge3 hz'_le_w hc'_16 hE_le_w hE_D_w hσw3 h_gap hσ'_hi hz'_hi h_tail
        have h_M_93 : (92 / 100 : ℝ) + 30 * C₃ / Real.log (z' : ℝ) ≤ 93 / 100 := by
          have h30 : 30 * C₃ / Real.log (z' : ℝ) ≤ 30 / 4000 := by
            calc 30 * C₃ / Real.log (z' : ℝ) = 30 * (C₃ / Real.log (z' : ℝ)) := by ring
              _ ≤ 30 * (1 / 4000 : ℝ) := mul_le_mul_of_nonneg_left hc'_4000 (by norm_num)
              _ = 30 / 4000 := by norm_num
          linarith only [h30]
        have h_M_le : M * ((92 / 100 : ℝ) + 30 * C₃ / Real.log (z' : ℝ)) * uPlus (σBox D η w) ≤
            (93 / 100 : ℝ) * M * uPlus (σBox D η w) := by
          have hu_nn := (uPlus_pos (by linarith only [hσw3])).le
          calc M * ((92 / 100 : ℝ) + 30 * C₃ / Real.log (z' : ℝ)) * uPlus (σBox D η w)
              ≤ M * (93 / 100 : ℝ) * uPlus (σBox D η w) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_M_93 hM_nn) hu_nn
            _ = (93 / 100 : ℝ) * M * uPlus (σBox D η w) := by ring
        have h_c_err := hc_err_le hz₀_lt_z'.le
        have h_r_err : 2 * S_up * r + 30 * (S_up + 1) ^ 2 * (C₃ / Real.log (z' : ℝ)) ≤
            (5 / 2 : ℝ) * S_up * r := by
          have h_rb : r_base ≤ (1 / 2 : ℝ) * S_up * r := by
            nlinarith only [hr_base_le_r, hr_base_pos, hS_up_ge25]
          linarith only [h_c_err, h_rb]
        linarith only [h_cut, h_M_le, h_r_err]
    have h_step_minus : 2 ≤ σBox D η z →
        deltaMinus D η E z₀ z ≤ (93 / 100 : ℝ) * M * uMinus (σBox D η z) + (5 / 2 : ℝ) * S_up * r := by
      intro hσz2
      rcases le_or_gt ((S_cut : ℝ) - 18) (σBox D η z) with h_big | h_small
      · have h_univ_z := (h_univ η hη (hη_le.trans hη₀_u) z₀ z D E hz₀_ge_u hz hD hE_ge hE_le hE_D).2 hσz2
        have hu_eq : uMinus (σBox D η z) = Real.exp (-(σBox D η z)) := rfl
        have hexp_le : Real.exp (-(σBox D η z)) ≤ Real.exp (-((S_cut : ℝ) - 18)) :=
          Real.exp_le_exp.mpr (by linarith only [h_big])
        have h_u_le : K₀ * uMinus (σBox D η z) ≤ r_base := by
          rw [hu_eq]
          exact (mul_le_mul_of_nonneg_left hexp_le (by dsimp [K₀]; norm_num)).trans h_tail_exp
        have h_r_le : r_base ≤ (5 / 2 : ℝ) * S_up * r := by
          nlinarith only [hr_base_le_r, hr_base_pos, hS_up_ge1]
        have h_M_nn : 0 ≤ (93 / 100 : ℝ) * M * uMinus (σBox D η z) :=
          mul_nonneg (mul_nonneg (by norm_num) hM_nn) (uMinus_pos _).le
        linarith only [h_univ_z, h_u_le, h_r_le, h_M_nn]
      · have hD_req4 : 4 * ((S_cut : ℝ) + 1) * Real.log (z₀ : ℝ) ≤ Real.log D := by
          have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
          have h4_le : 4 * S_up ≤ 4 * S_up * (2 : ℝ) ^ (n + 1) :=
            le_mul_of_one_le_right (by linarith only [hS_up_ge1]) hpow1
          change 4 * S_up * Real.log (z₀ : ℝ) ≤ Real.log D
          exact (mul_le_mul_of_nonneg_right h4_le hlogz₀_pos.le).trans hD_req
        obtain ⟨hz₀_lt_z', hz'_le_z, hσ'_lo, hσ'_hi⟩ :=
          step2_cut_point_bounds hη (hη_le.trans hη₀_10) hD hS_cut hz₀_ge2000 hz₀_ge_Scut hz hD_req4 h_small
        set z' := max z₀ ⌊D ^ (1 / ((1 + η) * (S_cut : ℝ)))⌋₊
        have hE_le_z' : ∀ p ∈ z'.primesBelow \ z₀.primesBelow, E p ≤ (p : ℝ) ^ (1 + η) :=
          fun p hp ↦ hE_le p (Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hz'_le_z) Subset.rfl hp)
        have hE_D_z' : ∀ p ∈ z'.primesBelow \ z₀.primesBelow, E p ≤ D :=
          fun p hp ↦ hE_D p (Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hz'_le_z) Subset.rfl hp)
        have hD_req_n : (4 * S_up * (2 : ℝ) ^ n) * Real.log (z₀ : ℝ) ≤ Real.log D := by
          have hle : 4 * S_up * (2 : ℝ) ^ n ≤ 4 * S_up * (2 : ℝ) ^ (n + 1) := by
            rw [pow_succ]; nlinarith only [hS_up_ge1, (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
          exact (mul_le_mul_of_nonneg_right hle hlogz₀_pos.le).trans hD_req
        have hz'_2 : 2 ≤ σBox D η z' := by
          have : (24 : ℝ) ≤ (S_cut : ℝ) := by exact_mod_cast hS_cut
          linarith only [this, hσ'_lo]
        have hz'_hi : deltaMinus D η E z₀ z' ≤ M * uMinus (σBox D η z') + r :=
          (ih η hη hη_le z₀ z' D E hz₀ hz₀_lt_z'.le hD hE_ge hE_le_z' hE_D_z' hD_req_n).2 hz'_2
        have h_tail : ∀ p ∈ z.primesBelow \ z'.primesBelow,
            deltaPlus (D / E p) η E z₀ p ≤ M * uPlus (σBox (D / E p) η p) + r := by
          intro p hp
          have hp_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
          have hp_lt_z : p < z := hp_mem.1
          have hz'_le_p : z' ≤ p := by
            by_contra hlt
            exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesBelow.mpr ⟨not_le.mp hlt, hp_mem.2⟩)
          have hz₀_le_p : z₀ ≤ p := hz₀_lt_z'.le.trans hz'_le_p
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.pos
          have hEp_pos : 0 < E p := lt_of_lt_of_le hp_pos (hE_ge p hp_mem.2.pos)
          have hp_in_z : p ∈ z.primesBelow \ z₀.primesBelow :=
            Finset.sdiff_subset_sdiff Subset.rfl (Nat.primesBelow_mono hz₀_lt_z'.le) hp
          obtain ⟨hEq_div, hEp_le_D⟩ :=
            all_Ep_le_D_div_Ep_of_sigma_ge_two hD hη hE_ge hz₀_2 hp_in_z hE_le hσz2
          have hD_sub : 1 ≤ D / E p := (one_le_div hEp_pos).mpr hEp_le_D
          have hE_le_p : ∀ q ∈ p.primesBelow \ z₀.primesBelow, E q ≤ (q : ℝ) ^ (1 + η) :=
            fun q hq ↦ hE_le q (Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hp_lt_z.le) Subset.rfl hq)
          have h_log_half : (1 / 2 : ℝ) * Real.log D ≤ Real.log (D / E p) := by
            have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD
            rw [Real.log_div hD_pos.ne' hEp_pos.ne']
            have h_Ep_log : Real.log (E p) ≤ (1 + η) * Real.log (p : ℝ) := by
              have h1 := Real.log_le_log hEp_pos (hE_le p hp_in_z)
              rwa [Real.log_rpow hp_pos] at h1
            have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
            have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
            have h_z_log : (1 + η) * Real.log (z : ℝ) ≤ (1 / 2 : ℝ) * Real.log D := by
              unfold σBox at hσz2
              have := (le_div_iff₀ (mul_pos (by linarith only [hη]) hlogz)).mp hσz2
              linarith only [this]
            have h_p_le_z : Real.log (p : ℝ) ≤ Real.log (z : ℝ) :=
              Real.log_le_log hp_pos (by exact_mod_cast hp_lt_z.le)
            have h_eta_nn : 0 ≤ 1 + η := by linarith only [hη]
            have h12 : (1 + η) * Real.log (p : ℝ) ≤ (1 / 2 : ℝ) * Real.log D :=
              (mul_le_mul_of_nonneg_left h_p_le_z h_eta_nn).trans h_z_log
            linarith only [h_Ep_log, h12]
          have hD_sub_req : (4 * S_up * (2 : ℝ) ^ n) * Real.log (z₀ : ℝ) ≤ Real.log (D / E p) := by
            have heq : (4 * S_up * (2 : ℝ) ^ (n + 1)) * Real.log (z₀ : ℝ) =
                2 * ((4 * S_up * (2 : ℝ) ^ n) * Real.log (z₀ : ℝ)) := by
              rw [pow_succ]; ring
            linarith only [hD_req, heq, h_log_half]
          have hσ_p : 1 ≤ σBox (D / E p) η p := by
            have h1 := σBox_step_ge (lt_of_lt_of_le zero_lt_one hD) hη hp_mem.2.two_le hEp_pos (hE_le p hp_in_z)
            have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_mem.2.one_lt)
            have hσ_mono : σBox D η z ≤ Real.log D / ((1 + η) * Real.log (p : ℝ)) := by
              unfold σBox
              refine div_le_div_of_nonneg_left (Real.log_nonneg hD) (mul_pos (by linarith only [hη]) hlogp)
                (mul_le_mul_of_nonneg_left (Real.log_le_log hp_pos (by exact_mod_cast hp_lt_z.le)) (by linarith only [hη]))
            linarith only [h1, hσ_mono, hσz2]
          exact (ih η hη hη_le z₀ p (D / E p) E hz₀ hz₀_le_p hD_sub hE_ge hE_le_p hEq_div hD_sub_req).1 hσ_p
        have h_gap : σBox D η z + 18 ≤ σBox D η z' := by
          have : (24 : ℝ) ≤ (S_cut : ℝ) := by exact_mod_cast hS_cut
          linarith only [h_small, hσ'_lo, this]
        have hz'_ge3 : 3 ≤ z' := by omega
        have hc'_4000 : C₃ / Real.log (z' : ℝ) ≤ 1 / 4000 := by
          have hlogz' : Real.log (z₀ : ℝ) ≤ Real.log (z' : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < z₀)) (by exact_mod_cast hz₀_lt_z'.le)
          exact (div_le_div_of_nonneg_left hC₃_nn hlogz₀_pos hlogz').trans hc₀_4000
        have hc'_16 : C₃ / Real.log (z' : ℝ) ≤ 1 / 16 := by linarith only [hc'_4000]
        have h_cut := deltaMinus_cut_step hC₃ hC₃_ge1 hM_nn hr_nn hS_up_ge1 hη hD hE_ge
          hz₀_2 hz₀_lt_z'.le hz'_ge3 hz'_le_z hc'_16 hE_le hE_D hσz2 h_gap hσ'_hi hz'_hi h_tail
        have h_M_93 : (92 / 100 : ℝ) + 30 * C₃ / Real.log (z' : ℝ) ≤ 93 / 100 := by
          have h30 : 30 * C₃ / Real.log (z' : ℝ) ≤ 30 / 4000 := by
            calc 30 * C₃ / Real.log (z' : ℝ) = 30 * (C₃ / Real.log (z' : ℝ)) := by ring
              _ ≤ 30 * (1 / 4000 : ℝ) := mul_le_mul_of_nonneg_left hc'_4000 (by norm_num)
              _ = 30 / 4000 := by norm_num
          linarith only [h30]
        have h_M_le : M * ((92 / 100 : ℝ) + 30 * C₃ / Real.log (z' : ℝ)) * uMinus (σBox D η z) ≤
            (93 / 100 : ℝ) * M * uMinus (σBox D η z) := by
          have hu_nn := (uMinus_pos (σBox D η z)).le
          calc M * ((92 / 100 : ℝ) + 30 * C₃ / Real.log (z' : ℝ)) * uMinus (σBox D η z)
              ≤ M * (93 / 100 : ℝ) * uMinus (σBox D η z) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_M_93 hM_nn) hu_nn
            _ = (93 / 100 : ℝ) * M * uMinus (σBox D η z) := by ring
        have h_c_err := hc_err_le hz₀_lt_z'.le
        have h_r_err : 2 * S_up * r + 30 * (S_up + 1) ^ 2 * (C₃ / Real.log (z' : ℝ)) ≤
            (5 / 2 : ℝ) * S_up * r := by
          have h_rb : r_base ≤ (1 / 2 : ℝ) * S_up * r := by
            nlinarith only [hr_base_le_r, hr_base_pos, hS_up_ge25]
          linarith only [h_c_err, h_rb]
        linarith only [h_cut, h_M_le, h_r_err]
    refine ⟨?_, ?_⟩
    · intro hσz1
      rcases le_or_gt 3 (σBox D η z) with hσz3 | hσz_lt3
      · have h3 := h_step_3 hz le_rfl hσz3
        have hM_eq : K₀ * (96 / 100 : ℝ) ^ (n + 1) = (96 / 100 : ℝ) * M := by
          dsimp [M]; rw [pow_succ]; ring
        have hr_eq : (12 * S_up) ^ (n + 1) * r_base = 12 * S_up * r := by
          dsimp [r]; rw [pow_succ]; ring
        have hu_nn := (uPlus_pos (by linarith only [hσz1])).le
        have h_m : (93 / 100 : ℝ) * M * uPlus (σBox D η z) ≤
            (96 / 100 : ℝ) * M * uPlus (σBox D η z) :=
          mul_le_mul_of_nonneg_right (by linarith only [hM_nn]) hu_nn
        have h_r : (5 / 2 : ℝ) * S_up * r ≤ 12 * S_up * r := by
          nlinarith only [hr_nn, hS_up_ge1]
        rw [hM_eq, hr_eq]
        linarith only [h3, h_m, h_r]
      · have hz₀_100 : 100 ≤ z₀ := by omega
        have hc₀_8 : C₃ / Real.log (z₀ : ℝ) ≤ 1 / 8 := by linarith only [hc₀_4000]
        obtain ⟨hz''_le_z, _⟩ :=
          extra_strip_measure_le hC₃ hC₃_ge1 hη (hη_le.trans hη₀_10) hD hE_ge hz₀_100 hz hc₀_8 hσz1 hσz_lt3
        set z'' := max z₀ ⌊D ^ (1 / (3 * (1 + η)))⌋₊
        have h_cut : deltaPlus D η E z₀ z'' ≤
            ((93 / 100 : ℝ) * M) * uPlus (σBox D η z'') + ((5 / 2 : ℝ) * S_up * r) := by
          rcases eq_or_lt_of_le (le_max_left z₀ ⌊D ^ (1 / (3 * (1 + η)))⌋₊) with h_eq | h_gt
          · have hz''_eq_z0 : z'' = z₀ := h_eq.symm
            rw [hz''_eq_z0]
            have hσz₀_1 : 1 ≤ σBox D η z₀ := by
              have := σBox_antitone_z hD hη.le hz₀_2 hz
              linarith only [this, hσz1]
            have hz0_le := deltaPlus_z0_le hD hE_ge hz₀_2 hσz₀_1
            have hu_nn := (uPlus_pos (by linarith only [hσz₀_1])).le
            have h_rhs_nn : 0 ≤ (93 / 100 : ℝ) * M * uPlus (σBox D η z₀) + (5 / 2 : ℝ) * S_up * r :=
              add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM_nn) hu_nn) (by nlinarith only [hr_nn, hS_up_ge1])
            linarith only [hz0_le, h_rhs_nn]
          · have hz''_eq : z'' = ⌊D ^ (1 / (3 * (1 + η)))⌋₊ := max_eq_right_of_lt (by omega)
            have hσz''_ge3 : 3 ≤ σBox D η z'' := by
              have hz''_pos : (0 : ℝ) < (z'' : ℝ) := by exact_mod_cast (by omega : 0 < z'')
              have hlogz'' : 0 < Real.log (z'' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z''))
              have h_le_rpow : (z'' : ℝ) ≤ D ^ (1 / (3 * (1 + η))) := by
                rw [hz''_eq]
                exact Nat.floor_le (Real.rpow_nonneg (by linarith only [hD]) _)
              have hlog_le : Real.log (z'' : ℝ) ≤ Real.log D / (3 * (1 + η)) := by
                have h1 := Real.log_le_log hz''_pos h_le_rpow
                rw [Real.log_rpow (by linarith only [hD])] at h1
                linarith only [h1, show 1 / (3 * (1 + η)) * Real.log D = Real.log D / (3 * (1 + η)) by ring]
              unfold σBox
              rw [le_div_iff₀ (mul_pos (by linarith only [hη]) hlogz'')]
              have hmul := (le_div_iff₀ (by positivity : 0 < 3 * (1 + η))).mp hlog_le
              linarith only [hmul, show Real.log (z'' : ℝ) * (3 * (1 + η)) = 3 * ((1 + η) * Real.log (z'' : ℝ)) by ring]
            exact h_step_3 (le_max_left _ _) hz''_le_z hσz''_ge3
        have hIH_1_3 : ∀ v : ℕ, v < z → ∀ (D'' : ℝ), 1 ≤ D'' → z₀ ≤ v →
            (∀ r ∈ v.primesBelow \ z₀.primesBelow, E r ≤ D'') →
            (3 ≤ σBox D'' η v → deltaPlus D'' η E z₀ v ≤ K₀ * uPlus (σBox D'' η v)) ∧
            (1 ≤ σBox D'' η v → σBox D'' η v < 3 →
              deltaPlus D'' η E z₀ v ≤ K₀ * uPlus (σBox D'' η v)) := by
          intro v hv D'' hD'' hzv hE_D''
          have hE_le_v : ∀ r ∈ v.primesBelow \ z₀.primesBelow, E r ≤ (r : ℝ) ^ (1 + η) :=
            fun r hr ↦ hE_le r (Finset.sdiff_subset_sdiff (Nat.primesBelow_mono hv.le) Subset.rfl hr)
          have hres := (h_univ η hη (hη_le.trans hη₀_u) z₀ v D'' E hz₀_ge_u hzv hD'' hE_ge hE_le_v hE_D'').1
          exact ⟨fun h3 ↦ hres (by linarith only [h3]), fun h1 _ ↦ hres h1⟩
        have h13 := deltaPlus_1_3_step hC₃ hC₃_ge1 (show (1 : ℝ) ≤ K₀ by dsimp [K₀]; norm_num)
          (mul_nonneg (by norm_num) hM_nn) (by nlinarith only [hr_nn, hS_up_ge1])
          hη (hη_le.trans hη₀_10) hD hE_ge hz₀_ge2000 hz hc₀_16 hE_le hE_D hσz1 hσz_lt3 h_cut hIH_1_3
        have hM_eq : K₀ * (96 / 100 : ℝ) ^ (n + 1) = (96 / 100 : ℝ) * M := by
          dsimp [M]; rw [pow_succ]; ring
        have hr_eq : (12 * S_up) ^ (n + 1) * r_base = 12 * S_up * r := by
          dsimp [r]; rw [pow_succ]; ring
        have h_coeff_le : (93 / 100 : ℝ) * (1 + 3 * C₃ / Real.log (z₀ : ℝ)) ≤ 96 / 100 := by
          have h3 : 3 * C₃ / Real.log (z₀ : ℝ) ≤ 3 / 4000 := by
            calc 3 * C₃ / Real.log (z₀ : ℝ) = 3 * (C₃ / Real.log (z₀ : ℝ)) := by ring
              _ ≤ 3 * (1 / 4000 : ℝ) := mul_le_mul_of_nonneg_left hc₀_4000 (by norm_num)
              _ = 3 / 4000 := by norm_num
          linarith only [h3]
        have hu_nn := (uPlus_pos (by linarith only [hσz1])).le
        have h_m_le : (93 / 100 : ℝ) * M * (1 + 3 * C₃ / Real.log (z₀ : ℝ)) * uPlus (σBox D η z) ≤
            (96 / 100 : ℝ) * M * uPlus (σBox D η z) := by
          calc (93 / 100 : ℝ) * M * (1 + 3 * C₃ / Real.log (z₀ : ℝ)) * uPlus (σBox D η z)
              = M * ((93 / 100 : ℝ) * (1 + 3 * C₃ / Real.log (z₀ : ℝ))) * uPlus (σBox D η z) := by ring
            _ ≤ M * (96 / 100 : ℝ) * uPlus (σBox D η z) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_coeff_le hM_nn) hu_nn
            _ = (96 / 100 : ℝ) * M * uPlus (σBox D η z) := by ring
        have h_r_le : 4 * ((5 / 2 : ℝ) * S_up * r) +
            700 * (4 + K₀) * (η + (8 * C₃ + 6) / Real.log (z₀ : ℝ)) ≤ 12 * S_up * r := by
          have h_rb_Sr : r_base ≤ S_up * r := by
            nlinarith only [hr_base_le_r, hr_base_pos, hS_up_ge25]
          have h_r_pos : 0 ≤ S_up * r := by nlinarith only [hr_nn, hS_up_ge25]
          linarith only [h_strip_err, h_rb_Sr, h_r_pos]
        rw [hM_eq, hr_eq]
        linarith only [h13, h_m_le, h_r_le]
    · intro hσz2
      have h2 := h_step_minus hσz2
      have hM_eq : K₀ * (96 / 100 : ℝ) ^ (n + 1) = (96 / 100 : ℝ) * M := by
        dsimp [M]; rw [pow_succ]; ring
      have hr_eq : (12 * S_up) ^ (n + 1) * r_base = 12 * S_up * r := by
        dsimp [r]; rw [pow_succ]; ring
      have hu_nn := (uMinus_pos (σBox D η z)).le
      have h_m : (93 / 100 : ℝ) * M * uMinus (σBox D η z) ≤
          (96 / 100 : ℝ) * M * uMinus (σBox D η z) :=
        mul_le_mul_of_nonneg_right (by linarith only [hM_nn]) hu_nn
      have h_r : (5 / 2 : ℝ) * S_up * r ≤ 12 * S_up * r := by
        nlinarith only [hr_nn, hS_up_ge1]
      rw [hM_eq, hr_eq]
      linarith only [h2, h_m, h_r]

/-- **A2_04c3 (Rosser–Iwaniec Barrier Bounds for `[z₀, z)`-Rough Box-Majorized Main Terms)**:
For every `ε > 0`, there exist `η₀ > 0`, `S₀ ≥ 20`, and `Z₀ ≥ 2` such that for all `0 < η ≤ η₀`,
`Z₀ ≤ z₀ ≤ z`, `S₀ * log z₀ ≤ log D`, and any prime majorant `E` with `p ≤ E p ≤ p^(1+η)` and
`E p ≤ D` on `[z₀, z)`, `riBoxRoughMainUpper` and `riBoxRoughMainLower` satisfy the `CHAMP-1B`
barrier bounds at `σ := Real.log D / ((1 + η) * Real.log z)` up to relative error `ε`. -/
theorem riBoxRoughMain_asymptotic_barrier_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ (η₀ S₀ : ℝ) (Z₀ : ℕ), 0 < η₀ ∧ 20 ≤ S₀ ∧ 2 ≤ Z₀ ∧
      ∀ (η : ℝ), 0 < η → η ≤ η₀ →
        ∀ (z₀ z : ℕ) (D : ℝ) (E : ℕ → ℝ),
          Z₀ ≤ z₀ → z₀ ≤ z → 1 ≤ D →
          (∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p) →
          (∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ (p : ℝ) ^ (1 + η)) →
          (∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ D) →
          S₀ * Real.log (z₀ : ℝ) ≤ Real.log D →
          let V_r : ℝ := ∏ p ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / (p : ℝ))
          let σ : ℝ := Real.log D / ((1 + η) * Real.log (z : ℝ))
          (1 ≤ σ → riBoxRoughMainUpper D E z₀ z ≤ V_r * (riPhiUpper σ + ε)) ∧
          (2 ≤ σ → V_r * (riPhiLower σ - ε) ≤ riBoxRoughMainLower D E z₀ z) := by
  obtain ⟨C₃, hC₃_ge1, hC₃⟩ := exists_mertensRatio_const
  obtain ⟨N, hN⟩ := step2_choose_N hε
  obtain ⟨S_cut, Z₀, η₀, hS_cut, hZ₀_10000, _hZ₀_Scut, hη₀_pos, _hη₀_10, h_ind⟩ :=
    step2_finite_induction hC₃ hC₃_ge1 hε N
  set S_up : ℝ := (S_cut : ℝ) + 1
  set S₀ : ℝ := max 20 (4 * S_up * (2 : ℝ) ^ N)
  refine ⟨η₀, S₀, Z₀, hη₀_pos, le_max_left _ _, by omega, ?_⟩
  intro η hη hη_le z₀ z D E hz₀ hz hD_ge1 hE_ge hE_le hE_D hS₀_D
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hS_req_N : (4 * S_up * (2 : ℝ) ^ N) * Real.log (z₀ : ℝ) ≤ Real.log D :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogz₀_pos.le).trans hS₀_D
  have h_N_bd := h_ind N η hη hη_le z₀ z D E hz₀ hz hD_ge1 hE_ge hE_le hE_D hS_req_N
  set r_base : ℝ := ε / (100 * (12 * S_up) ^ (N + 1))
  have h_rN_le : (12 * S_up) ^ N * r_base ≤ ε / 100 := by
    have h12 : 1 ≤ 12 * S_up := by
      have : (24 : ℝ) ≤ (S_cut : ℝ) := by exact_mod_cast hS_cut
      dsimp [S_up]; linarith only [this]
    calc (12 * S_up) ^ N * r_base
        = ε / (100 * (12 * S_up)) := by
            dsimp [r_base]; rw [pow_succ]; field_simp [(by linarith only [h12] : 12 * S_up ≠ 0)]
      _ ≤ ε / 100 :=
          div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith only [h12])
  have hVz_pos : 0 < mertensRough z₀ z := mertensRough_pos z₀ z
  have h_eps_sum : ε / 4 + ε / 100 ≤ ε := by linarith only [hε]
  refine ⟨fun hσ1 ↦ ?_, fun hσ2 ↦ ?_⟩
  · have h_dp := h_N_bd.1 hσ1
    have hu_le3 : uPlus (σBox D η z) ≤ 3 := by
      rcases lt_or_ge (σBox D η z) 3 with h3 | h3
      · have hu_eq : uPlus (σBox D η z) = 3 / σBox D η z * Real.exp (-3) := by
          unfold uPlus; simp only [h3, ↓reduceIte]
        have hexp_le : Real.exp (-3 : ℝ) ≤ 1 := by simp [Real.exp_le_one_iff]
        have hdiv_le : 3 / σBox D η z ≤ 3 := div_le_self (by norm_num) hσ1
        rw [hu_eq]
        calc 3 / σBox D η z * Real.exp (-3) ≤ 3 * 1 :=
              mul_le_mul hdiv_le hexp_le (Real.exp_pos _).le (by norm_num)
          _ = 3 := by norm_num
      · have hnot : ¬ σBox D η z < 3 := by linarith only [h3]
        unfold uPlus; simp only [hnot, ↓reduceIte]
        have hneg : -(σBox D η z) ≤ 0 := by linarith only [h3]
        have hexp_le : Real.exp (-(σBox D η z)) ≤ 1 := Real.exp_le_one_iff.mpr hneg
        linarith only [hexp_le]
    have h_m_bd : (5000 * (96 / 100 : ℝ) ^ N) * uPlus (σBox D η z) ≤ ε / 4 := by
      calc (5000 * (96 / 100 : ℝ) ^ N) * uPlus (σBox D η z)
          ≤ (5000 * (96 / 100 : ℝ) ^ N) * 3 := mul_le_mul_of_nonneg_left hu_le3 (by positivity)
        _ = 5000 * (96 / 100 : ℝ) ^ N * 3 := by ring
        _ ≤ ε / 4 := hN
    have h_dp_eps : deltaPlus D η E z₀ z ≤ ε := by
      have h_add := add_le_add h_m_bd h_rN_le
      exact h_dp.trans (h_add.trans h_eps_sum)
    have h_V_eq : ∏ p ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / (p : ℝ)) = mertensRough z₀ z := rfl
    have h_sig_eq : Real.log D / ((1 + η) * Real.log (z : ℝ)) = σBox D η z := rfl
    rw [h_V_eq, h_sig_eq]
    unfold deltaPlus at h_dp_eps
    have := mul_le_mul_of_nonneg_left
      (show riBoxRoughMainUpper D E z₀ z / mertensRough z₀ z ≤ riPhiUpper (σBox D η z) + ε by linarith only [h_dp_eps])
      hVz_pos.le
    rwa [mul_div_cancel₀ _ hVz_pos.ne'] at this
  · have h_dm := h_N_bd.2 hσ2
    have hu_le3 : uMinus (σBox D η z) ≤ 3 := by
      change 2 ≤ σBox D η z at hσ2
      unfold uMinus
      have hneg : -(σBox D η z) ≤ 0 := by linarith only [hσ2]
      have hexp_le : Real.exp (-(σBox D η z)) ≤ 1 := Real.exp_le_one_iff.mpr hneg
      linarith only [hexp_le]
    have h_m_bd : (5000 * (96 / 100 : ℝ) ^ N) * uMinus (σBox D η z) ≤ ε / 4 := by
      calc (5000 * (96 / 100 : ℝ) ^ N) * uMinus (σBox D η z)
          ≤ (5000 * (96 / 100 : ℝ) ^ N) * 3 := mul_le_mul_of_nonneg_left hu_le3 (by positivity)
        _ = 5000 * (96 / 100 : ℝ) ^ N * 3 := by ring
        _ ≤ ε / 4 := hN
    have h_dm_eps : deltaMinus D η E z₀ z ≤ ε := by
      have h_add := add_le_add h_m_bd h_rN_le
      exact h_dm.trans (h_add.trans h_eps_sum)
    have h_V_eq : ∏ p ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / (p : ℝ)) = mertensRough z₀ z := rfl
    have h_sig_eq : Real.log D / ((1 + η) * Real.log (z : ℝ)) = σBox D η z := rfl
    rw [h_V_eq, h_sig_eq]
    unfold deltaMinus at h_dm_eps
    have := mul_le_mul_of_nonneg_left
      (show riPhiLower (σBox D η z) - ε ≤ riBoxRoughMainLower D E z₀ z / mertensRough z₀ z by linarith only [h_dm_eps])
      hVz_pos.le
    rwa [mul_div_cancel₀ _ hVz_pos.ne'] at this


end Andrica
