import Andrica.SubNyquistLogSeparationAndBessel
import Andrica.TwosComplementGhostCarryAndMidpointTotient
import Andrica.CototientChasmAndRoughGateway

/-!
# Task `T165` — Discrete `ℓ^{4/3} × ℓ^4` Hölder Fourth-Moment Reduction & `2M`-Complement Product Cototient Chasm

Isolated Neon proof task (`Andrica/Tasks/T165_DisjointHolderFourthMomentAndProductCototient.lean`).
Read `Andrica/SubNyquistLogSeparationAndBessel.lean` (`T145.3`), `Andrica/CototientChasmAndRoughGateway.lean` (`T144`,
whole file — its `cototient_case_a`, `cototient_case_b1`, `cototient_case_b2` did NOT use `m ≤ U_n`!), and
`Andrica/TwosComplementGhostCarryAndMidpointTotient.lean` (`T143.3`: `midpoint_reflected_coprime_odd_composite_pairs`) first!

Gate-0 verified with **`0` violations across `9,344,801` composites `≤ 10,010,000` and `1,540,309` `T143.3` midpoint pairs**
in `research/scratch/wave35_gate0_t162_t166.py`:
1. `sum_mul_pow_four_le_rpow_four_thirds_cubed_mul_pow_four`:
   Elementary `MeasureTheory`-free discrete `(4 / 3, 4)` Hölder inequality:
   `(∑ u ∈ S, a u * b u) ^ 4 ≤ (∑ u ∈ S, |a u| ^ (4 / 3 : ℝ)) ^ 3 * (∑ u ∈ S, (b u) ^ 4)`.
   **25-Line Two-Step Cauchy–Schwarz Proof**:
   - First bound `|∑ u ∈ S, a u * b u| ≤ ∑ u ∈ S, |a u| * |b u|`, and write
     `|a u| * |b u| = (|a u| ^ (2 / 3 : ℝ)) * (|a u| ^ (1 / 3 : ℝ) * |b u|)` (`via ← Real.rpow_add` if `a u ≠ 0`, `0` if `a u = 0`).
   - Apply `Finset.sum_mul_sq_le_sq_mul_sq S` once:
     `(∑ u ∈ S, |a u| * |b u|) ^ 2 ≤ (∑ u ∈ S, |a u| ^ (4 / 3 : ℝ)) * (∑ u ∈ S, |a u| ^ (2 / 3 : ℝ) * (b u) ^ 2)`.
   - Square both sides (`gcongr`), then apply `Finset.sum_mul_sq_le_sq_mul_sq S (fun u ↦ |a u| ^ (2 / 3 : ℝ)) (fun u ↦ (b u) ^ 2)`:
     `(∑ u ∈ S, |a u| ^ (2 / 3 : ℝ) * (b u) ^ 2) ^ 2 ≤ (∑ u ∈ S, |a u| ^ (4 / 3 : ℝ)) * (∑ u ∈ S, (b u) ^ 4)`!
   - Combine (`ring` + `(∑ a * b)^4 = |∑ a * b|^4`)!
2. `sum_mul_disjoint_cofactor_window_pow_four_le_holder`:
   Direct 3-line corollary of `T165.1` for disjoint cofactor windows `Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)`
   (upgrading `T145.3`'s `(2, 2)` Bessel bound to `(4 / 3, 4)` so narrow sub-band `[14 / 30, 1 / 2]` Type-II cancellation
   reduces to the short-interval fourth moment `∑_u (∑_{v ∈ J_u} b v) ^ 4`!).
3. `sqrt_add_one_and_two_mul_le_sub_totient_of_gt_nthPrime`:
   **Upper-Bound-Free Composite Cototient Theorem**: For ALL `n, m : ℕ` with `11 ≤ nthPrime n`, `nthPrime n < m`
   (**without** assuming `m ≤ counterexampleUpper n`!), and `¬ m.Prime`:
   - `Nat.sqrt (nthPrime n) + 1 ≤ m - m.totient`, AND
   - if `m ≠ m.minFac ^ 2`, `2 * Nat.sqrt (nthPrime n) + 1 ≤ m - m.totient`!
   *Proof hint*: Notice in `CototientChasmAndRoughGateway.lean` that `m ∈ counterexampleInterval n` was ONLY used in
   `two_mul_sqrt_add_one_le_sub_totient_of_composite` to get `p < m` AND `q = k → m = (s + 1)^2`! Here `q = m.minFac` and
   `k = m / q`: if `q = k`, then `m = m.minFac ^ 2`, where `q.Prime` gives `m.totient = q * (q - 1)` (`Nat.totient_prime_pow_succ`
   at `k = 1` or `Nat.totient_mul_of_dvd`), so `m - m.totient = q`; since `q ^ 2 = m > p ≥ s ^ 2`, `q > s`, i.e., `s + 1 ≤ q = m - m.totient`!
   And if `q ≠ k` (`i.e. m ≠ m.minFac ^ 2`), `q < k` holds identically and the exact same 3 cases (`q ∤ k`, `q ∣ k ∧ q ∤ r`, `q ∣ k ∧ q ∣ r`)
   from `T144` give `2 * s + 1 ≤ m - m.totient` (`and since s + 1 ≤ 2 * s + 1`, also `s + 1 ≤ m - m.totient`)!
4. `midpoint_reflected_product_cototient_chasm`:
   **Coupled `T143.3` `2M`-Complement Product Cototient Chasm**:
   For `1 ≤ n`, `11 ≤ nthPrime n`, and `1 ≤ j < primeHalfGap n` with `Odd (primeMidpoint n - j)` and `Nat.Coprime j (primeMidpoint n)`:
   By `midpoint_reflected_coprime_odd_composite_pairs` (`T143.3`), `a := M - j` and `b := M + j` satisfy `p_n < a`, `p_n < b`,
   `¬ a.Prime`, `¬ b.Prime`, `Nat.Coprime a b`, `a + b = 2 * M`, and `a * b = M ^ 2 - j ^ 2`.
   By `Nat.Coprime.totient_mul`, `(M ^ 2 - j ^ 2).totient = a.totient * b.totient`.
   For `t ∈ {s + 1, 2 * s + 1}` with `t ≤ a - a.totient` and `t ≤ b - b.totient` (`note 2 * s + 1 ≤ s ^ 2 + 2 ≤ a < b` for `3 ≤ s`!):
   `a.totient ≤ a - t` and `b.totient ≤ b - t`, so `a.totient * b.totient ≤ (a - t) * (b - t)`, and in `ℤ` (`or ℕ`):
   `a * b - (a - t) * (b - t) = t * (a + b - t) = t * (2 * M - t)`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T165.1 (Elementary Discrete `ℓ^{4/3} × ℓ^4` Hölder Inequality)**:
For any `S : Finset ℕ` and `a b : ℕ → ℝ`,
`(∑ u ∈ S, a u * b u) ^ 4 ≤ (∑ u ∈ S, |a u| ^ (4 / 3 : ℝ)) ^ 3 * (∑ u ∈ S, (b u) ^ 4)`. -/
theorem sum_mul_pow_four_le_rpow_four_thirds_cubed_mul_pow_four
    (S : Finset ℕ) (a b : ℕ → ℝ) :
    (∑ u ∈ S, a u * b u) ^ 4 ≤
      (∑ u ∈ S, |a u| ^ (4 / 3 : ℝ)) ^ 3 * (∑ u ∈ S, (b u) ^ 4) := by
  have hpow4 : (∑ u ∈ S, a u * b u) ^ 4 = |∑ u ∈ S, a u * b u| ^ 4 := by
    calc (∑ u ∈ S, a u * b u) ^ 4
        = ((∑ u ∈ S, a u * b u) ^ 2) ^ 2 := by ring
      _ = (|∑ u ∈ S, a u * b u| ^ 2) ^ 2 := by rw [sq_abs]
      _ = |∑ u ∈ S, a u * b u| ^ 4 := by ring
  rw [hpow4]
  let f : ℕ → ℝ := fun u ↦ |a u| ^ (2 / 3 : ℝ)
  let g : ℕ → ℝ := fun u ↦ |a u| ^ (1 / 3 : ℝ) * |b u|
  have hfg : ∀ u, f u * g u = |a u| * |b u| := by
    intro u
    dsimp [f, g]
    rcases eq_or_ne (a u) 0 with hu | hu
    · simp [hu, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
    · have hpos : 0 < |a u| := abs_pos.mpr hu
      rw [← mul_assoc, ← Real.rpow_add hpos]
      norm_num
  have hf2 : ∀ u, (f u) ^ 2 = |a u| ^ (4 / 3 : ℝ) := by
    intro u
    dsimp [f]
    rw [← Real.rpow_natCast (|a u| ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul (abs_nonneg (a u))]
    norm_num
  have hg2 : ∀ u, (g u) ^ 2 = |a u| ^ (2 / 3 : ℝ) * (b u) ^ 2 := by
    intro u
    dsimp [g]
    rw [mul_pow, ← Real.rpow_natCast (|a u| ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul (abs_nonneg (a u)), sq_abs]
    norm_num
  have htri : |∑ u ∈ S, a u * b u| ≤ ∑ u ∈ S, f u * g u := by
    calc |∑ u ∈ S, a u * b u|
        ≤ ∑ u ∈ S, |a u * b u| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u ∈ S, |a u| * |b u| := Finset.sum_congr rfl fun u _ ↦ abs_mul _ _
      _ = ∑ u ∈ S, f u * g u := Finset.sum_congr rfl fun u _ ↦ (hfg u).symm
  have hcs1 : (∑ u ∈ S, f u * g u) ^ 2 ≤
      (∑ u ∈ S, |a u| ^ (4 / 3 : ℝ)) * (∑ u ∈ S, |a u| ^ (2 / 3 : ℝ) * (b u) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S f g
    simp_rw [hf2, hg2] at h
    exact h
  have hsq1 : |∑ u ∈ S, a u * b u| ^ 2 ≤
      (∑ u ∈ S, |a u| ^ (4 / 3 : ℝ)) * (∑ u ∈ S, |a u| ^ (2 / 3 : ℝ) * (b u) ^ 2) :=
    (pow_le_pow_left₀ (abs_nonneg _) htri 2).trans hcs1
  have hsq2 : |∑ u ∈ S, a u * b u| ^ 4 ≤
      (∑ u ∈ S, |a u| ^ (4 / 3 : ℝ)) ^ 2 * (∑ u ∈ S, |a u| ^ (2 / 3 : ℝ) * (b u) ^ 2) ^ 2 := by
    have h := pow_le_pow_left₀ (sq_nonneg _) hsq1 2
    calc |∑ u ∈ S, a u * b u| ^ 4
        = (|∑ u ∈ S, a u * b u| ^ 2) ^ 2 := by ring
      _ ≤ ((∑ u ∈ S, |a u| ^ (4 / 3 : ℝ)) * (∑ u ∈ S, |a u| ^ (2 / 3 : ℝ) * (b u) ^ 2)) ^ 2 := h
      _ = (∑ u ∈ S, |a u| ^ (4 / 3 : ℝ)) ^ 2 * (∑ u ∈ S, |a u| ^ (2 / 3 : ℝ) * (b u) ^ 2) ^ 2 := by ring
  have hcs2 : (∑ u ∈ S, |a u| ^ (2 / 3 : ℝ) * (b u) ^ 2) ^ 2 ≤
      (∑ u ∈ S, |a u| ^ (4 / 3 : ℝ)) * (∑ u ∈ S, (b u) ^ 4) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun u ↦ |a u| ^ (2 / 3 : ℝ)) (fun u ↦ (b u) ^ 2)
    have h1 : ∀ u, (|a u| ^ (2 / 3 : ℝ)) ^ 2 = |a u| ^ (4 / 3 : ℝ) := hf2
    have h2 : ∀ u, ((b u) ^ 2) ^ 2 = (b u) ^ 4 := fun u ↦ by ring
    simp_rw [h1, h2] at h
    exact h
  have ha_sq_nonneg : 0 ≤ (∑ u ∈ S, |a u| ^ (4 / 3 : ℝ)) ^ 2 := sq_nonneg _
  calc |∑ u ∈ S, a u * b u| ^ 4
      ≤ (∑ u ∈ S, |a u| ^ (4 / 3 : ℝ)) ^ 2 * (∑ u ∈ S, |a u| ^ (2 / 3 : ℝ) * (b u) ^ 2) ^ 2 := hsq2
    _ ≤ (∑ u ∈ S, |a u| ^ (4 / 3 : ℝ)) ^ 2 * ((∑ u ∈ S, |a u| ^ (4 / 3 : ℝ)) * (∑ u ∈ S, (b u) ^ 4)) :=
        mul_le_mul_of_nonneg_left hcs2 ha_sq_nonneg
    _ = (∑ u ∈ S, |a u| ^ (4 / 3 : ℝ)) ^ 3 * (∑ u ∈ S, (b u) ^ 4) := by ring

/-- **T165.2 (Disjoint-Window `(4 / 3, 4)` Bilinear Fourth-Moment Inequality)**:
Upgrades `T145.3` so any short-interval bilinear cofactor sum over `S` (`including narrow sub-band [⌊p_n^{14/30}⌋, p_n / H]`)
is controlled by `(∑_{u ∈ S} |a u|^{4/3})^3` times the fourth moment `∑_{u ∈ S} (∑_{v ∈ J_u} b v)^4`. -/
theorem sum_mul_disjoint_cofactor_window_pow_four_le_holder
    (n : ℕ) (S : Finset ℕ) (a b : ℕ → ℝ) :
    (∑ u ∈ S, a u * ∑ v ∈ Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u), b v) ^ 4 ≤
      (∑ u ∈ S, |a u| ^ (4 / 3 : ℝ)) ^ 3 *
      (∑ u ∈ S, (∑ v ∈ Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u), b v) ^ 4) :=
  sum_mul_pow_four_le_rpow_four_thirds_cubed_mul_pow_four S a
    (fun u ↦ ∑ v ∈ Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u), b v)

private lemma totient_prime_mul_le_t165 {q : ℕ} (hq : q.Prime) :
    ∀ r : ℕ, (q * r).totient ≤ (q - 1) * r := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    by_cases hqr : q ∣ r
    · obtain ⟨t, rfl⟩ := hqr
      have ht_pos : 0 < t := Nat.pos_of_ne_zero (fun h ↦ hr0 (by simp [h]))
      have hq2 : 2 ≤ q := hq.two_le
      have ht_lt : t < q * t := by nlinarith only [ht_pos, hq2]
      have hdiv : q ∣ q * t := dvd_mul_right q t
      calc
        (q * (q * t)).totient = q * (q * t).totient := Nat.totient_mul_of_dvd hdiv
        _ ≤ q * ((q - 1) * t) := Nat.mul_le_mul_left q (ih t ht_lt)
        _ = (q - 1) * (q * t) := by ring
    · calc
        (q * r).totient = (q - 1) * r.totient := Nat.totient_mul_of_prime_of_not_dvd hq hqr
        _ ≤ (q - 1) * r := Nat.mul_le_mul_left (q - 1) (Nat.totient_le r)

private lemma poly_b2_gt_eight_cube_t165 {s : ℕ} (hs8 : 8 ≤ s) :
    (2 * s) ^ 3 < (s ^ 2 + 2) ^ 2 := by
  have hsZ : (8 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs8
  have hZ : (2 * (s : ℤ)) ^ 3 < ((s : ℤ) ^ 2 + 2) ^ 2 := by
    have hdiff :
        ((s : ℤ) ^ 2 + 2) ^ 2 - (2 * (s : ℤ)) ^ 3 =
          (s : ℤ) ^ 3 * ((s : ℤ) - 8) + 4 * (s : ℤ) ^ 2 + 4 := by ring
    have h1 : 0 ≤ (s : ℤ) ^ 3 * ((s : ℤ) - 8) := mul_nonneg (by positivity) (by linarith only [hsZ])
    have h2 : 0 ≤ 4 * (s : ℤ) ^ 2 := by positivity
    linarith only [hdiff, h1, h2]
  exact_mod_cast hZ

private lemma poly_b1_gt_sub_two_cube_t165 {s : ℕ} (hs3 : 3 ≤ s) :
    (2 * s - 2) ^ 3 < (s ^ 2 + 2) ^ 2 := by
  have h2s : 2 ≤ 2 * s := by omega
  have hZ : (2 * (s : ℤ) - 2) ^ 3 < ((s : ℤ) ^ 2 + 2) ^ 2 := by
    have hdiff :
        ((s : ℤ) ^ 2 + 2) ^ 2 - (2 * (s : ℤ) - 2) ^ 3 =
          ((s : ℤ) * ((s : ℤ) - 4)) ^ 2 + 12 * ((s : ℤ) - 1) ^ 2 := by ring
    have h1 : 0 ≤ ((s : ℤ) * ((s : ℤ) - 4)) ^ 2 := sq_nonneg _
    have h2 : 0 < 12 * ((s : ℤ) - 1) ^ 2 := by
      have hsZ : (3 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs3
      have hsub : (2 : ℤ) ≤ (s : ℤ) - 1 := by linarith only [hsZ]
      nlinarith only [hsub]
    linarith only [hdiff, h1, h2]
  zify [h2s]
  exact hZ

private lemma cototient_case_b2_t165 {n p s m q k r t : ℕ}
    (hp_def : p = nthPrime n) (hs_def : s = Nat.sqrt p)
    (hs3 : 3 ≤ s) (hmI : p < m) (hm_ge : s ^ 2 + 2 ≤ m)
    (hq2 : 2 ≤ q) (hqk : q * k = m) (hr : k = q * r) (ht : r = q * t) (ht1 : 1 ≤ t)
    (hm_tot : m.totient ≤ q * ((q - 1) * r)) :
    2 * s + 1 ≤ m - m.totient := by
  have hid : q * ((q - 1) * r) + k = m := by
    have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
    calc
      q * ((q - 1) * r) + k = q * ((q - 1) * r) + q * r := by rw [hr]
      _ = (q - 1 + 1) * (q * r) := by ring
      _ = q * (q * r) := by rw [hq1]
      _ = m := by rw [← hr, hqk]
  have hk_le_cot : k ≤ m - m.totient := by omega
  suffices hk_ge : 2 * s + 1 ≤ k by omega
  by_contra hk_lt
  have hk_le : k ≤ 2 * s := by omega
  have hk_eq : k = q * q * t := by rw [hr, ht]; ring
  have hq2_le_k : q ^ 2 ≤ k := by
    rw [sq, hk_eq]
    exact le_mul_of_one_le_right (Nat.zero_le _) ht1
  by_cases hs8 : 8 ≤ s
  · have h1 : (s ^ 2 + 2) ^ 2 ≤ (q * k) ^ 2 := Nat.pow_le_pow_left (hqk.symm ▸ hm_ge) 2
    have h2 : (q * k) ^ 2 ≤ k ^ 3 := by
      calc
        (q * k) ^ 2 = q ^ 2 * k ^ 2 := by ring
        _ ≤ k * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) hq2_le_k
        _ = k ^ 3 := by ring
    have h3 : k ^ 3 ≤ (2 * s) ^ 3 := Nat.pow_le_pow_left hk_le 3
    have h4 := poly_b2_gt_eight_cube_t165 hs8
    omega
  · have hq2_14 : q ^ 2 ≤ 14 := by omega
    have hq_le3 : q ≤ 3 := by
      by_contra hgt3
      have hge4 : 4 ≤ q := by omega
      have : 16 ≤ q ^ 2 := by nlinarith only [hge4]
      omega
    rcases (by omega : q = 2 ∨ q = 3) with rfl | rfl
    · have hk_4t : k = 4 * t := by omega
      have hm_8t : m = 8 * t := by omega
      by_cases hs4 : 4 ≤ s
      · have hs7 : s ≤ 7 := by omega
        nlinarith only [hm_ge, hm_8t, hk_4t, hk_le, hs4, hs7]
      · have hs_eq3 : s = 3 := by omega
        rw [hs_eq3] at hm_ge hk_le
        omega
    · have hk_9t : k = 9 * t := by omega
      have hm_27t : m = 27 * t := by omega
      by_cases ht2 : 2 ≤ t
      · omega
      · have ht_eq1 : t = 1 := by omega
        have hm_27 : m = 27 := by omega
        have hp_le26 : p ≤ 26 := by omega
        have hp_prime : p.Prime := hp_def ▸ nthPrime_prime n
        have hp_ne24 : p ≠ 24 := fun h ↦ (by decide : ¬ Nat.Prime 24) (h ▸ hp_prime)
        have hp_ne25 : p ≠ 25 := fun h ↦ (by decide : ¬ Nat.Prime 25) (h ▸ hp_prime)
        have hp_ne26 : p ≠ 26 := fun h ↦ (by decide : ¬ Nat.Prime 26) (h ▸ hp_prime)
        have hp_le23 : p ≤ 23 := by omega
        have hs_lt5 : s < 5 := by
          rw [hs_def]
          exact Nat.sqrt_lt'.mpr (by omega : p < 5 ^ 2)
        omega

private lemma cototient_case_b1_t165 {s m q k r : ℕ}
    (hs3 : 3 ≤ s) (hm_ge : s ^ 2 + 2 ≤ m) (hq2 : 2 ≤ q) (hr2 : 2 ≤ r)
    (hq_le_r : q ≤ r) (hqk : q * k = m) (hr : k = q * r)
    (hm_tot : m.totient ≤ q * ((q - 1) * (r - 1))) :
    2 * s + 1 ≤ m - m.totient := by
  have hid : q * ((q - 1) * (r - 1)) + k + q * (q - 1) = m := by
    have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
    have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
    calc
      q * ((q - 1) * (r - 1)) + k + q * (q - 1)
          = q * ((q - 1) * (r - 1 + 1) + r) := by rw [hr]; ring
      _ = q * ((q - 1 + 1) * r) := by rw [hr1]; ring
      _ = q * (q * r) := by rw [hq1]
      _ = m := by rw [← hr, hqk]
  have hqq1 : 2 ≤ q * (q - 1) := by
    have hqm1 : 1 ≤ q - 1 := by omega
    nlinarith only [hq2, hqm1]
  have hcot_ge : k + 2 ≤ m - m.totient := by omega
  suffices hk_ge : 2 * s - 1 ≤ k by omega
  by_contra hk_lt
  have hk_le : k ≤ 2 * s - 2 := by omega
  have hq2_le_k : q ^ 2 ≤ k := by
    rw [sq, hr]
    exact Nat.mul_le_mul_left q hq_le_r
  have h1 : (s ^ 2 + 2) ^ 2 ≤ (q * k) ^ 2 := Nat.pow_le_pow_left (hqk.symm ▸ hm_ge) 2
  have h2 : (q * k) ^ 2 ≤ k ^ 3 := by
    calc
      (q * k) ^ 2 = q ^ 2 * k ^ 2 := by ring
      _ ≤ k * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) hq2_le_k
      _ = k ^ 3 := by ring
  have h3 : k ^ 3 ≤ (2 * s - 2) ^ 3 := Nat.pow_le_pow_left hk_le 3
  have h4 := poly_b1_gt_sub_two_cube_t165 hs3
  omega

private lemma cototient_case_a_t165 {s m q k : ℕ}
    (hs3 : 3 ≤ s) (hm_ge : s ^ 2 + 2 ≤ m) (hq2 : 2 ≤ q) (hk2 : 2 ≤ k)
    (hq_eq : q = m.minFac) (hqk : q * k = m)
    (hm_tot : m.totient ≤ (q - 1) * (k - 1)) :
    2 * s + 1 ≤ m - m.totient := by
  have hid : (q - 1) * (k - 1) + (q + k - 1) = m := by
    have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
    have hsum : q + k - 1 = (q - 1) + (k - 1) + 1 := by omega
    calc
      (q - 1) * (k - 1) + (q + k - 1)
          = (q - 1) * (k - 1) + ((q - 1) + (k - 1) + 1) := by rw [hsum]
      _ = (q - 1 + 1) * (k - 1 + 1) := by ring
      _ = q * k := by rw [hq1, hk1]
      _ = m := hqk
  have hcot_ge : q + k - 1 ≤ m - m.totient := by omega
  suffices hsum_ge : 2 * s + 2 ≤ q + k by omega
  by_contra hlt_sum
  by_cases hle_2s : q + k ≤ 2 * s
  · have h4m : 4 * m ≤ (q + k) ^ 2 := by
      rw [← hqk]
      have hZ : 4 * ((q : ℤ) * (k : ℤ)) ≤ ((q : ℤ) + (k : ℤ)) ^ 2 := by
        have hsq0 : 0 ≤ ((k : ℤ) - (q : ℤ)) ^ 2 := sq_nonneg _
        have hidZ : ((q : ℤ) + (k : ℤ)) ^ 2 - 4 * ((q : ℤ) * (k : ℤ)) = ((k : ℤ) - (q : ℤ)) ^ 2 := by ring
        linarith only [hidZ, hsq0]
      exact_mod_cast hZ
    have hsq : (q + k) ^ 2 ≤ (2 * s) ^ 2 := Nat.pow_le_pow_left hle_2s 2
    have h4s2 : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
    omega
  · have hsum_eq : q + k = 2 * s + 1 := by omega
    have h2_dvd_m : 2 ∣ m := by
      rw [← hqk]
      rcases Nat.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact dvd_mul_of_dvd_left ⟨t, by omega⟩ k
      · refine dvd_mul_of_dvd_right ⟨s - t, ?_⟩ q
        omega
    have hq_le2 : q ≤ 2 := by
      rw [hq_eq]
      exact Nat.minFac_le_of_dvd (by decide) h2_dvd_m
    have hq_eq2 : q = 2 := by omega
    have hk_eq : k = 2 * s - 1 := by omega
    have hm_eq : m = 4 * s - 2 := by rw [← hqk, hq_eq2, hk_eq]; omega
    have hcontr : 4 * s - 2 < s ^ 2 + 2 := by
      have hsZ : (3 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs3
      have hZ : 4 * (s : ℤ) - 2 < (s : ℤ) ^ 2 + 2 := by
        have hsub : (1 : ℤ) ≤ (s : ℤ) - 2 := by linarith only [hsZ]
        have hsq1 : (1 : ℤ) ≤ ((s : ℤ) - 2) ^ 2 := by nlinarith only [hsub]
        have hexp : ((s : ℤ) ^ 2 + 2) - (4 * (s : ℤ) - 2) = ((s : ℤ) - 2) ^ 2 := by ring
        linarith only [hsq1, hexp]
      zify [show 2 ≤ 4 * s by omega]
      exact hZ
    omega

/-- **T165.3 (Upper-Bound-Free Composite Cototient Chasm Above `p_n ≥ 11`)**:
For every `n, m : ℕ` with `11 ≤ nthPrime n`, `nthPrime n < m` (with no upper bound `m ≤ U_n` needed!), and `¬ m.Prime`,
`⌊√p_n⌋ + 1 ≤ m - φ(m)`, and whenever `m ≠ m.minFac ^ 2`, `2 * ⌊√p_n⌋ + 1 ≤ m - φ(m)`. -/
theorem sqrt_add_one_and_two_mul_le_sub_totient_of_gt_nthPrime {n m : ℕ}
    (hp11 : 11 ≤ nthPrime n) (hpm : nthPrime n < m) (hnp : ¬ m.Prime) :
    Nat.sqrt (nthPrime n) + 1 ≤ m - m.totient ∧
      (m ≠ m.minFac ^ 2 → 2 * Nat.sqrt (nthPrime n) + 1 ≤ m - m.totient) := by
  let p := nthPrime n
  let s := Nat.sqrt p
  have hs3 : 3 ≤ s := Nat.le_sqrt'.mpr (by omega)
  have hs2_le_p : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hs2_ne_p : s ^ 2 ≠ p := by
    intro heq
    have hnot : ¬ (s ^ 2).Prime := by
      rw [sq]
      exact Nat.not_prime_mul (by omega) (by omega)
    exact hnot (heq ▸ nthPrime_prime n)
  have hm_ge : s ^ 2 + 2 ≤ m := by omega
  have hm_ne1 : m ≠ 1 := by omega
  let q := m.minFac
  let k := m / q
  have hq : q.Prime := Nat.minFac_prime hm_ne1
  have hq2 : 2 ≤ q := hq.two_le
  have hqk_eq : q * k = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hq_le_k : q ≤ k := by
    by_contra hgt
    have hk_lt_q : k < q := by omega
    have hqk_lt : q * k < q ^ 2 := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_left hk_lt_q (by omega)
    have hq_sq_le : q ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    omega
  have hnon_sq : m ≠ m.minFac ^ 2 → 2 * s + 1 ≤ m - m.totient := by
    intro hnsq
    have hq_ne_k : q ≠ k := by
      intro heq
      apply hnsq
      calc m = q * k := hqk_eq.symm
        _ = q * q := by rw [heq]
        _ = m.minFac ^ 2 := by rw [← sq]
    have hq_lt_k : q + 1 ≤ k := by omega
    by_cases hqk : q ∣ k
    · obtain ⟨r, hr⟩ := hqk
      have hr_ge2 : 2 ≤ r := by
        by_cases hr0 : r = 0
        · rw [hr0, mul_zero] at hr; omega
        · by_cases hr1 : r = 1
          · rw [hr1, mul_one] at hr; omega
          · omega
      have hq_le_r : q ≤ r := by
        have hr_ne1 : r ≠ 1 := by omega
        have hrp : r.minFac.Prime := Nat.minFac_prime hr_ne1
        have hdvd_m : r.minFac ∣ m := by
          refine dvd_trans (Nat.minFac_dvd r) ⟨q * q, ?_⟩
          rw [← hqk_eq, hr]
          ring
        exact le_trans (Nat.minFac_le_of_dvd hrp.two_le hdvd_m) (Nat.minFac_le (by omega))
      by_cases hqr : q ∣ r
      · obtain ⟨t, ht⟩ := hqr
        have ht1 : 1 ≤ t := by
          by_contra ht0
          have h0 : t = 0 := by omega
          rw [h0, mul_zero] at ht
          omega
        have hm_tot : m.totient ≤ q * ((q - 1) * r) := by
          have h1 : m.totient = q * k.totient := by
            rw [← hqk_eq]
            exact Nat.totient_mul_of_dvd ⟨r, hr⟩
          rw [h1, hr]
          exact Nat.mul_le_mul_left q (totient_prime_mul_le_t165 hq r)
        exact cototient_case_b2_t165 rfl rfl hs3 hpm hm_ge hq2 hqk_eq hr ht ht1 hm_tot
      · have hm_tot : m.totient ≤ q * ((q - 1) * (r - 1)) := by
          have h1 : m.totient = q * ((q - 1) * r.totient) := by
            calc
              m.totient = (q * k).totient := by rw [hqk_eq]
              _ = q * k.totient := Nat.totient_mul_of_dvd ⟨r, hr⟩
              _ = q * ((q - 1) * r.totient) := by
                  rw [hr, Nat.totient_mul_of_prime_of_not_dvd hq hqr]
          have hr_tot : r.totient ≤ r - 1 :=
            (Nat.lt_iff_le_pred (by omega)).mp (Nat.totient_lt r (by omega))
          rw [h1]
          exact Nat.mul_le_mul_left q (Nat.mul_le_mul_left (q - 1) hr_tot)
        exact cototient_case_b1_t165 hs3 hm_ge hq2 hr_ge2 hq_le_r hqk_eq hr hm_tot
    · have hm_tot : m.totient ≤ (q - 1) * (k - 1) := by
        have h1 : m.totient = (q - 1) * k.totient := by
          rw [← hqk_eq]
          exact Nat.totient_mul_of_prime_of_not_dvd hq hqk
        have hk_tot : k.totient ≤ k - 1 :=
          (Nat.lt_iff_le_pred (by omega)).mp (Nat.totient_lt k (by omega))
        rw [h1]
        exact Nat.mul_le_mul_left (q - 1) hk_tot
      exact cototient_case_a_t165 hs3 hm_ge hq2 (by omega) rfl hqk_eq hm_tot
  refine ⟨?_, hnon_sq⟩
  by_cases hsq : m = m.minFac ^ 2
  · have hq_tot : m.totient = q * (q - 1) := by
      have htot := Nat.totient_prime_pow hq (by decide : 0 < 2)
      change (m.minFac ^ 2).totient = m.minFac ^ (2 - 1) * (m.minFac - 1) at htot
      rw [← hsq] at htot
      simpa [q] using htot
    have hsub_eq : m - m.totient = q := by
      have hm_eq : m = q * q := by
        calc m = m.minFac ^ 2 := hsq
          _ = q * q := by rw [sq]
      rw [hq_tot, hm_eq]
      have hmul : q * (q - 1) + q = q * q := by
        have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
        calc
          q * (q - 1) + q = q * (q - 1 + 1) := by ring
          _ = q * q := by rw [hq1]
      omega
    have hs_lt_q : s < q := by
      have hs2_lt_q2 : s ^ 2 < q ^ 2 := by
        calc s ^ 2 ≤ p := hs2_le_p
          _ < m := hpm
          _ = q ^ 2 := hsq
      nlinarith only [hs2_lt_q2]
    dsimp [s, p] at hs_lt_q
    omega
  · exact le_trans (by omega : s + 1 ≤ 2 * s + 1) (hnon_sq hsq)

/-- **T165.4 (Coupled `T143.3` `2M`-Complement Product Cototient Chasm)**:
On every `T143.3` reflected coprime odd composite pair `(M - j, M + j)` inside `(p_n, p_{n+1})` (`11 ≤ p_n`),
`(M^2 - j^2) - φ(M^2 - j^2) ≥ (s + 1) * (2 * M - s - 1)`, and `≥ (2 * s + 1) * (2 * M - 2 * s - 1)` whenever
neither `M - j` nor `M + j` is the square of its least prime factor. -/
theorem midpoint_reflected_product_cototient_chasm {n j : ℕ}
    (hn : 1 ≤ n) (hp11 : 11 ≤ nthPrime n)
    (hj1 : 1 ≤ j) (hjD : j < primeHalfGap n)
    (hodd : Odd (primeMidpoint n - j)) (hcop : Nat.Coprime j (primeMidpoint n)) :
    let M := primeMidpoint n
    let s := Nat.sqrt (nthPrime n)
    (s + 1) * (2 * M - s - 1) ≤ (M ^ 2 - j ^ 2) - (M ^ 2 - j ^ 2).totient ∧
      (M - j ≠ (M - j).minFac ^ 2 → M + j ≠ (M + j).minFac ^ 2 →
        (2 * s + 1) * (2 * M - 2 * s - 1) ≤ (M ^ 2 - j ^ 2) - (M ^ 2 - j ^ 2).totient) := by
  intro M s
  have hT143 := midpoint_reflected_coprime_odd_composite_pairs hn hj1 hjD hodd hcop
  set a := M - j
  set b := M + j
  have hpa : nthPrime n < a := hT143.1
  have hab : a < b := hT143.2.1
  have hpb : nthPrime n < b := lt_trans hpa hab
  have ha_np : ¬ a.Prime := hT143.2.2.2.2.2.1
  have hb_np : ¬ b.Prime := hT143.2.2.2.2.2.2.1
  have hcop_ab : Nat.Coprime a b := hT143.2.2.2.2.2.2.2.1
  have hjM : j ≤ M := by
    by_contra hgt
    have : M - j = 0 := Nat.sub_eq_zero_of_le (by omega)
    dsimp [a] at hpa
    omega
  have hprod_eq : M ^ 2 - j ^ 2 = a * b := by
    have hj2M2 : j ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hjM 2
    dsimp [a, b]
    zify [hjM, hj2M2]
    ring
  have hsum_eq : a + b = 2 * M := by
    dsimp [a, b]
    omega
  have htot_mul : (M ^ 2 - j ^ 2).totient = a.totient * b.totient := by
    rw [hprod_eq]
    exact Nat.totient_mul hcop_ab
  have hs3 : 3 ≤ s := Nat.le_sqrt'.mpr (by omega)
  have hs2_le_p : s ^ 2 ≤ nthPrime n := Nat.sqrt_le' (nthPrime n)
  have h2s1_le_a : 2 * s + 1 ≤ a := by
    have h2s1_le_s2 : 2 * s + 1 ≤ s ^ 2 := by nlinarith only [hs3]
    omega
  have h2s1_le_b : 2 * s + 1 ≤ b := le_trans h2s1_le_a hab.le
  have hcouple : ∀ t : ℕ, t ≤ a - a.totient → t ≤ b - b.totient → t ≤ a → t ≤ b →
      t * (2 * M - t) ≤ (M ^ 2 - j ^ 2) - (M ^ 2 - j ^ 2).totient := by
    intro t hta htb hta_le htb_le
    rw [htot_mul, hprod_eq]
    have ha_tot_le : a.totient ≤ a - t := by
      have := Nat.totient_le a
      omega
    have hb_tot_le : b.totient ≤ b - t := by
      have := Nat.totient_le b
      omega
    have hmul_tot : a.totient * b.totient ≤ (a - t) * (b - t) :=
      Nat.mul_le_mul ha_tot_le hb_tot_le
    have hsub_le_prod : (a - t) * (b - t) ≤ a * b :=
      Nat.mul_le_mul (Nat.sub_le a t) (Nat.sub_le b t)
    have hid_eq : a * b - (a - t) * (b - t) = t * (2 * M - t) := by
      have ht_2M : t ≤ 2 * M := by omega
      zify [hsub_le_prod, hta_le, htb_le, ht_2M]
      have hsumZ : (a : ℤ) + (b : ℤ) = 2 * (M : ℤ) := by exact_mod_cast hsum_eq
      linear_combination (t : ℤ) * hsumZ
    omega
  have ha_cot := sqrt_add_one_and_two_mul_le_sub_totient_of_gt_nthPrime hp11 hpa ha_np
  have hb_cot := sqrt_add_one_and_two_mul_le_sub_totient_of_gt_nthPrime hp11 hpb hb_np
  refine ⟨?_, ?_⟩
  · have h1 := hcouple (s + 1) ha_cot.1 hb_cot.1 (by omega) (by omega)
    simpa [Nat.sub_sub] using h1
  · intro hna hnb
    have h2 := hcouple (2 * s + 1) (ha_cot.2 hna) (hb_cot.2 hnb) h2s1_le_a h2s1_le_b
    simpa [Nat.sub_sub] using h2

end Andrica
