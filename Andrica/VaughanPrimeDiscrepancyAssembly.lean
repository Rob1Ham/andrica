import Andrica.LevelPointFiveEightFiveEngine
import Andrica.SmallLargeDivisorSieveSplit
import Andrica.RichertWeightedSieveIdentity

/-!
# Task `A2_04b3` — Unconditional Level `D = X^{0.585}` Product-Sieve & Vaughan Prime-Twisted Remainder Assembly

Isolated Neon proof task (`Andrica/Tasks/A2_04b3_VaughanPrimeDiscrepancyAssembly.lean`).
Wires `Andrica.LevelPointFiveEightFiveEngine` (`A2_04b2`), `Andrica.SmallLargeDivisorSieveSplit`
(`A2_04c2`), `Andrica.ExponentialBoxPartition` (`A2_04c1`), `Andrica.IwaniecEpsBoxDiscretization`
(`A2_04a`), and `Andrica.AsymVaughanAndDispersedTypeII` (`T116.1`, `T116.2`) into the two
complete remainder bounds required by `A2_04c` (unconditional `P₂` in every large Andrica window):

1. `eventually_product_sieve_discrepancy_level_point585` (`A2_04b3.1`):
   For any fixed `η > 0` (`η ≤ 1 / 100`) and `c_z > 0` (`c_z ≤ 1 / 4000`), setting
   `H := ⌊2 * Real.sqrt X⌋₊ + 1`, `D_lo := X ^ (5 / 10000)`, `D_hi := X ^ (585 / 1000)`,
   `z₀ := ⌊X ^ c_z⌋₊`, `z := ⌊D_hi ^ (1 / 4)⌋₊`, `E := expBoxUpper z₀ z η`:
   for all sufficiently large `X`, ALL THREE product-sieve discrepancy sums
   `(riLowerSet D_lo z₀, riBoxRoughUpperSet D_hi E z₀ z)`,
   `(riUpperSet D_lo z₀, riBoxRoughLowerSet D_hi E z₀ z)`, and
   `(riUpperSet D_lo z₀, riBoxRoughUpperSet D_hi E z₀ z)`
   have absolute value `≤ (H : ℝ) / (Real.log (X : ℝ)) ^ 2`.
2. `eventually_richert_prime_twisted_discrepancy_level_point585` (`A2_04b3.2`):
   For the same parameters and `y := D_hi ^ (100 / 137 : ℝ)`, splitting `p ∈ (⌊y⌋₊ + 1).primesBelow \ z.primesBelow`
   into dyadic prime blocks `(P, P']` with level `D_P := D_hi / (2 * P)`:
   for all sufficiently large `X`, the total Richert prime-twisted product-sieve discrepancy
   `∑ k ∈ Finset.range (Nat.log 2 (⌊y⌋₊ + 1) + 1), |∑ p ∈ ((min (2 * 2^k) (⌊y⌋₊ + 1)).primesBelow \ (max z (2^k)).primesBelow), (1 - Real.log p / Real.log y) * ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet (D_hi / (2 * max z (2^k))) E z₀ z, μ d_lo * μ d_hi * (|Ioc X (X+H) ∩ (p d_lo d_hi)ℕ| - H / (p d_lo d_hi))|`
   is `≤ (H : ℝ) / (Real.log (X : ℝ)) ^ 2`!

### Blueprint Summary
- **Non-coprime helper** (sharpening `A2_04a.3` across all `d_lo ≤ D_lo` simultaneously):
  For `S_lo ⊆ Icc 1 ⌊D_lo⌋₊` and `z₀`-rough `S_m, S_r ⊆ Icc 1 ⌊D_hi⌋₊`:
  * Actual count: `∑ d_lo, ∑ m, ∑ r (¬ Coprime m r), |A ∩ (d_lo m r)ℕ| ≤ ∑ n ∈ A_bad, (n.divisors.card)^3`
    (since `d_lo, m, r` all divide `n`), bounded by `(2 H / z₀ + z) * C * X^{c_z / 2} = O(X^{1/2 - c_z/2})` via `A2_03a.3` + `T180.1`!
  * Main term: `∑ d_lo, ∑ m, ∑ r (¬ Coprime m r), H / (d_lo m r) ≤ (2 H / z₀) * (1 + log D_hi)^3 = O(X^{1/2 - c_z} (log X)^3)`.
  * Same argument with an extra prime `p` (`d_lo, p, m, r` all divide `n` → `(n.divisors.card)^4`, `T180.1` at `ε = c_z / 8`)!
- **Theorem 1 (`A2_04b3.1`)**:
  Partition `riBoxRoughUpperSet / LowerSet D_hi E z₀ z` into `≤ (J + 2)^(L + 1) = O_{η, c_z}(1)` tuples `T` (`A2_04c1.2`),
  factor each `T` via `A2_04a.2` at `M₀ = X^{373/1000}`, `R₀ = D_hi / M₀ = X^{212/1000}`,
  drop `Coprime m r` via the non-coprime helper, absorb `d_lo` into `m' = d_lo * m ≤ X^{3735/10000} < X^{375/1000}`,
  split dyadically (`A2_04c1.3`), and apply `A2_04b2.1` (`O((log X)^2 * X^{0.498})`)!
- **Theorem 2 (`A2_04b3.2`)**:
  On each dyadic block `(P, P']` (`P = max z (2^k)`, `P' = min (2 * 2^k) (⌊y⌋₊ + 1) - 1`, `D_P = D_hi / (2 * P)`):
  - **Low/Mid (`P' ≤ X^{372/1000}`)**: Factor `T` at `M₀ = min D_P (X^{373/1000} / P')`, `R₀ = D_P / M₀`,
    absorb `p * d_lo * m` into `m' ≤ X^{3735/10000} < X^{375/1000}`, and call `A2_04b2.1`!
  - **High (`X^{372/1000} < P' ≤ y`)**:
    1. Replace primes by `Λ(k) * (w_p(k) / Real.log k)` (prime-power error `≤ 2 √P' * D_lo * D_P * log X = O(X^{0.428} log X)`).
    2. Abel summation removes monotone `w_p(k) / Real.log k ∈ [0, 1]`, reducing to `∑_{k ∈ Ioc P P''} Λ(k) (...)`.
    3. Apply `vaughan_vonMangoldt_asym_eq` (`T116.1`) with `U = V = ⌊X^{95/1000}⌋₊`:
       - Type `I₁` / `I₂` with `b > X^{372/1000}`: call `A2_04b2.2` (`useLog = true` / `false`)!
       - Type `I₁` / `I₂` with `b ≤ X^{372/1000}` & Type `II` (split `a ≤ b` vs `b < a`): dyadic-split `a, b`,
         partition `d_hi` into `O(1)` tuples `T` (`A2_04c1.2`), factor via `A2_04a.2`, drop `Coprime`,
         absorb `d_lo` into `d₁' = d_lo * d₁`, and call `A2_04b2.3` (`O((log X)^5 * X^{0.4985})`)!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Finset ArithmeticFunction Filter

/-! ### Section 1: Elementary Real, Log, Cast, Abel Summation & Asymptotic Helpers -/

private lemma eventually_const_mul_rpow_le {A B α β : ℝ} (hB : 0 < B) (hαβ : α < β) :
    ∀ᶠ X : ℕ in Filter.atTop, A * (X : ℝ) ^ α ≤ B * (X : ℝ) ^ β := by
  have h1 : ∀ᶠ X : ℕ in Filter.atTop, (1 : ℝ) ≤ (X : ℝ) :=
    (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop).eventually_ge_atTop 1
  have h2 : ∀ᶠ X : ℕ in Filter.atTop, A / B ≤ (X : ℝ) ^ (β - α) :=
    ((tendsto_rpow_atTop (sub_pos.mpr hαβ)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (A / B)
  filter_upwards [h1, h2] with X hX1 hX2
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hX2 (mul_pos hB (Real.rpow_pos_of_pos hXpos α)).le
  calc
    A * (X : ℝ) ^ α = (A / B) * (B * (X : ℝ) ^ α) := by field_simp [hB.ne']
    _ ≤ (X : ℝ) ^ (β - α) * (B * (X : ℝ) ^ α) := hmul
    _ = B * ((X : ℝ) ^ (β - α) * (X : ℝ) ^ α) := by ring
    _ = B * (X : ℝ) ^ β := by
          rw [← Real.rpow_add hXpos]
          congr 2; ring

private lemma log_le_inv_mul_rpow_local {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x ≤ (1 / ε) * x ^ ε := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 ε)
  rw [Real.log_rpow hx0] at h1
  have h2 : ε * Real.log x ≤ x ^ ε := by linarith
  rw [one_div, mul_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀ hε).mpr (by linarith)

private lemma sum_inv_Icc_le_local {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlog_step : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)))
      rw [Real.log_div hk_pos.ne' (by positivity)] at h1
      have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

private lemma abs_disc_le_one (X H d : ℕ) (hd : 1 ≤ d) :
    |(((Finset.Ioc X (X + H)).filter (fun n ↦ d ∣ n)).card : ℝ) -
        (H : ℝ) / (d : ℝ)| ≤ 1 := by
  have hd_pos : 0 < d := by omega
  have hd_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hbij :
      ((Finset.Ioc X (X + H)).filter (fun n ↦ d ∣ n)).card =
        (Finset.Ioc (X / d) ((X + H) / d)).card := by
    refine Finset.card_bij (fun n _ ↦ n / d) ?_ ?_ ?_
    · intro n hn
      have hn_f := Finset.mem_filter.mp hn
      have hn_i := Finset.mem_Ioc.mp hn_f.1
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hn_f.2
      have hlt : X / d < n / d := by
        by_contra hle
        have h1 : n ≤ d * (X / d) := (hmul ▸ Nat.mul_le_mul_left d (Nat.le_of_not_lt hle))
        have h2 := h1.trans (Nat.mul_div_le X d)
        omega
      exact Finset.mem_Ioc.mpr ⟨hlt, Nat.div_le_div_right hn_i.2⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 : d ∣ n₁ := (Finset.mem_filter.mp hn₁).2
      have h2 : d ∣ n₂ := (Finset.mem_filter.mp hn₂).2
      calc
        n₁ = d * (n₁ / d) := (Nat.mul_div_cancel' h1).symm
        _ = d * (n₂ / d) := by rw [heq]
        _ = n₂ := Nat.mul_div_cancel' h2
    · intro k hk
      have hk_i := Finset.mem_Ioc.mp hk
      refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right d k⟩,
        Nat.mul_div_cancel_left k hd_pos⟩
      · by_contra hle
        have hk_le : k ≤ X / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
        omega
      · rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hd_pos).mp hk_i.2
  rw [hbij, Nat.card_Ioc, Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right X H))]
  have hbound : ∀ M : ℕ, (M : ℝ) / (d : ℝ) - 1 < ((M / d : ℕ) : ℝ) ∧
      ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
    intro M
    constructor
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_real]
      have hlt : M < d * (M / d + 1) := by
        have := Nat.lt_div_mul_add (a := M) hd_pos
        linarith [mul_comm d (M / d + 1)]
      have hlt' : (M : ℝ) < (d : ℝ) * (((M / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
      linarith
    · rw [le_div_iff₀ hd_real]
      exact_mod_cast Nat.div_mul_le_self M d
  have h1 := hbound X
  have h2 := hbound (X + H)
  have hadd : ((X + H : ℕ) : ℝ) / (d : ℝ) = (X : ℝ) / (d : ℝ) + (H : ℝ) / (d : ℝ) := by
    push_cast; ring
  rw [hadd] at h2
  rw [abs_le]
  constructor <;> linarith

private lemma abs_abel_sum_Ico_le {a b : ℕ} (hab : a < b) (g u : ℕ → ℝ) {G B : ℝ}
    (hg_anti : ∀ k, a ≤ k → k + 1 < b → g (k + 1) ≤ g k)
    (hg_nn : ∀ k ∈ Finset.Ico a b, 0 ≤ g k)
    (hg_top : g a ≤ G)
    (hu_bd : ∀ P' ∈ Finset.Icc (a + 1) b, |∑ k ∈ Finset.Ico a P', u k| ≤ B) :
    |∑ k ∈ Finset.Ico a b, g k * u k| ≤ G * B := by
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hu_bd (a + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have hab' : a ≤ b' := by omega
  let U : ℕ → ℝ := fun j ↦ ∑ k ∈ Finset.Ico a j, u k
  have hU_step : ∀ k ∈ Finset.Ico a (b' + 1), u k = U (k + 1) - U k := by
    intro k hk
    have hka : a ≤ k := (Finset.mem_Ico.mp hk).1
    dsimp [U]
    rw [Finset.sum_Ico_succ_top hka]; ring
  have hsum_id :
      (∑ k ∈ Finset.Ico a (b' + 1), g k * u k) =
        g b' * U (b' + 1) + ∑ j ∈ Finset.Ico a b', (g j - g (j + 1)) * U (j + 1) := by
    have h1 : (∑ k ∈ Finset.Ico a (b' + 1), g k * u k) =
        (∑ k ∈ Finset.Ico a (b' + 1), g k * U (k + 1)) -
          ∑ k ∈ Finset.Ico a (b' + 1), g k * U k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ by rw [hU_step k hk]; ring
    have h2 : (∑ k ∈ Finset.Ico a (b' + 1), g k * U (k + 1)) =
        g b' * U (b' + 1) + ∑ j ∈ Finset.Ico a b', g j * U (j + 1) := by
      rw [Finset.sum_Ico_succ_top hab', add_comm]
    have h3 : (∑ k ∈ Finset.Ico a (b' + 1), g k * U k) =
        ∑ j ∈ Finset.Ico a b', g (j + 1) * U (j + 1) := by
      have ha_lt : a < b' + 1 := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot ha_lt]
      have hUa : U a = 0 := by simp [U]
      rw [hUa, mul_zero, zero_add]
      have hbij : ∀ m,
          (∑ k ∈ Finset.Ico (a + 1) (m + 1), g k * U k) =
            ∑ j ∈ Finset.Ico a m, g (j + 1) * U (j + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          by_cases ham : a ≤ m
          · rw [Finset.sum_Ico_succ_top (by omega : a + 1 ≤ m + 1),
              Finset.sum_Ico_succ_top ham, ih]
          · have h1' : m + 1 ≤ a := by omega
            rw [Finset.Ico_eq_empty_of_le (by omega), Finset.Ico_eq_empty_of_le h1']
            simp
      exact hbij b'
    rw [h1, h2, h3]
    have hsub : (∑ j ∈ Finset.Ico a b', g j * U (j + 1)) -
        ∑ j ∈ Finset.Ico a b', g (j + 1) * U (j + 1) =
        ∑ j ∈ Finset.Ico a b', (g j - g (j + 1)) * U (j + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have htel_aux : ∀ m : ℕ, a ≤ m → (∑ j ∈ Finset.Ico a m, (g j - g (j + 1))) = g a - g m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      ring
  have htel : (∑ j ∈ Finset.Ico a b', (g j - g (j + 1))) = g a - g b' := htel_aux b' hab'
  rw [hsum_id]
  calc
    |g b' * U (b' + 1) + ∑ j ∈ Finset.Ico a b', (g j - g (j + 1)) * U (j + 1)|
      ≤ |g b' * U (b' + 1)| + |∑ j ∈ Finset.Ico a b', (g j - g (j + 1)) * U (j + 1)| :=
          abs_add_le _ _
    _ ≤ |g b'| * |U (b' + 1)| + ∑ j ∈ Finset.Ico a b', |g j - g (j + 1)| * |U (j + 1)| := by
          rw [abs_mul]
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul]
    _ ≤ g b' * B + ∑ j ∈ Finset.Ico a b', (g j - g (j + 1)) * B := by
          have hb'_mem : b' ∈ Finset.Ico a (b' + 1) := Finset.mem_Ico.mpr ⟨hab', Nat.lt_succ_self _⟩
          have hgb'_nn : 0 ≤ g b' := hg_nn b' hb'_mem
          have hUb' : |U (b' + 1)| ≤ B := hu_bd (b' + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          refine add_le_add ?_ (Finset.sum_le_sum fun j hj ↦ ?_)
          · rw [abs_of_nonneg hgb'_nn]
            exact mul_le_mul_of_nonneg_left hUb' hgb'_nn
          · have hj_i := Finset.mem_Ico.mp hj
            have hdiff_nn : 0 ≤ g j - g (j + 1) := sub_nonneg.mpr (hg_anti j hj_i.1 (by omega))
            rw [abs_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_left
              (hu_bd (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hdiff_nn
    _ = (g b' + ∑ j ∈ Finset.Ico a b', (g j - g (j + 1))) * B := by
          rw [← Finset.sum_mul]; ring
    _ = g a * B := by rw [htel]; ring
    _ ≤ G * B := mul_le_mul_of_nonneg_right hg_top hB_nn

/-! ### Section 2: Shared Multi-Factor Non-Coprime Error Bound -/

private lemma noncoprime_five_factor_error_bound
    {X H z₀ z D_lo_nat D_hi_nat K_a K_b : ℕ} {W_ab N_div : ℝ}
    (hH1 : 1 ≤ H) (hz₀ : 2 ≤ z₀) (_hz : z₀ ≤ z)
    (hDlo1 : 1 ≤ D_lo_nat) (hDhi1 : 1 ≤ D_hi_nat) (hKa1 : 1 ≤ K_a) (hKb1 : 1 ≤ K_b)
    (hWab : 0 ≤ W_ab) (hNdiv_nn : 0 ≤ N_div)
    (hdiv : ∀ n ∈ Finset.Ioc X (X + H), (n.divisors.card : ℝ) ≤ N_div)
    (S_ab : Finset (ℕ × ℕ)) (w_ab : ℕ → ℕ → ℝ)
    (hSab : ∀ q ∈ S_ab, q.1 ∈ Finset.Icc 1 K_a ∧ q.2 ∈ Finset.Icc 1 K_b)
    (hwab : ∀ q ∈ S_ab, |w_ab q.1 q.2| ≤ W_ab)
    (S_lo : Finset ℕ) (hSlo : ∀ d ∈ S_lo, 1 ≤ d ∧ d ≤ D_lo_nat)
    (S_m S_r : Finset ℕ)
    (hSm : ∀ m ∈ S_m, 1 ≤ m ∧ m ≤ D_hi_nat ∧ Squarefree m ∧ ∀ p ∈ m.primeFactors, z₀ ≤ p ∧ p < z)
    (hSr : ∀ r ∈ S_r, 1 ≤ r ∧ r ≤ D_hi_nat ∧ Squarefree r ∧ ∀ p ∈ r.primeFactors, z₀ ≤ p ∧ p < z) :
    |∑ q ∈ S_ab, ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
        w_ab q.1 q.2 * (ArithmeticFunction.moebius d_lo : ℝ) *
          (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
          ((((Finset.Ioc X (X + H)).filter (fun n ↦ q.1 * q.2 * d_lo * m * r ∣ n)).card : ℝ) -
            (H : ℝ) / ((q.1 * q.2 * d_lo * m * r : ℕ) : ℝ))| ≤
      W_ab * N_div ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
        W_ab * (1 + Real.log (K_a : ℝ)) * (1 + Real.log (K_b : ℝ)) *
          (1 + Real.log (D_lo_nat : ℝ)) * ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (D_hi_nat : ℝ)) ^ 2) := by
  let A := Finset.Ioc X (X + H)
  let Δ : ℕ → ℝ := fun k ↦ ((A.filter (fun n ↦ k ∣ n)).card : ℝ) - (H : ℝ) / (k : ℝ)
  have htri :
      |∑ q ∈ S_ab, ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
          w_ab q.1 q.2 * (ArithmeticFunction.moebius d_lo : ℝ) *
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
            Δ (q.1 * q.2 * d_lo * m * r)| ≤
        W_ab * (∑ q ∈ S_ab, ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
            ((A.filter (fun n ↦ q.1 * q.2 * d_lo * m * r ∣ n)).card : ℝ)) +
          W_ab * (∑ q ∈ S_ab, ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
            (H : ℝ) / ((q.1 * q.2 * d_lo * m * r : ℕ) : ℝ)) := by
    have h1 :
        |∑ q ∈ S_ab, ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
            w_ab q.1 q.2 * (ArithmeticFunction.moebius d_lo : ℝ) *
              (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
              Δ (q.1 * q.2 * d_lo * m * r)| ≤
          ∑ q ∈ S_ab, |∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
              w_ab q.1 q.2 * (ArithmeticFunction.moebius d_lo : ℝ) *
                (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                Δ (q.1 * q.2 * d_lo * m * r)| :=
      Finset.abs_sum_le_sum_abs _ S_ab
    have h2 :
        (∑ q ∈ S_ab, |∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
            w_ab q.1 q.2 * (ArithmeticFunction.moebius d_lo : ℝ) *
              (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
              Δ (q.1 * q.2 * d_lo * m * r)|) ≤
          ∑ q ∈ S_ab, ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
            W_ab * (((A.filter (fun n ↦ q.1 * q.2 * d_lo * m * r ∣ n)).card : ℝ) +
              (H : ℝ) / ((q.1 * q.2 * d_lo * m * r : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d_lo _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      have hμ1 : |(ArithmeticFunction.moebius d_lo : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d_lo)
      have hμ2 : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
      have hμ3 : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
      have hΔ : |Δ (q.1 * q.2 * d_lo * m * r)| ≤
          ((A.filter (fun n ↦ q.1 * q.2 * d_lo * m * r ∣ n)).card : ℝ) +
            (H : ℝ) / ((q.1 * q.2 * d_lo * m * r : ℕ) : ℝ) := by
        dsimp [Δ]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      calc
        |w_ab q.1 q.2| * |(ArithmeticFunction.moebius d_lo : ℝ)| *
            |(ArithmeticFunction.moebius m : ℝ)| * |(ArithmeticFunction.moebius r : ℝ)| *
            |Δ (q.1 * q.2 * d_lo * m * r)|
          ≤ W_ab * 1 * 1 * 1 *
              (((A.filter (fun n ↦ q.1 * q.2 * d_lo * m * r ∣ n)).card : ℝ) +
                (H : ℝ) / ((q.1 * q.2 * d_lo * m * r : ℕ) : ℝ)) := by
              gcongr; exact hwab q hq
        _ = _ := by ring
    refine h1.trans (h2.trans_eq ?_)
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hact_bd :
      (∑ q ∈ S_ab, ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
          ((A.filter (fun n ↦ q.1 * q.2 * d_lo * m * r ∣ n)).card : ℝ)) ≤
        N_div ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) := by
    let BadMR : Finset (ℕ × ℕ) := (S_m ×ˢ S_r).filter (fun p ↦ ¬ Nat.Coprime p.1 p.2)
    let All5 : Finset ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) := S_ab ×ˢ (S_lo ×ˢ BadMR)
    let A_bad : Finset ℕ := A.filter (fun n ↦ ∃ p ∈ (z + 1).primesBelow \ z₀.primesBelow, p ^ 2 ∣ n)
    have hrewrite :
        (∑ q ∈ S_ab, ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
            ((A.filter (fun n ↦ q.1 * q.2 * d_lo * m * r ∣ n)).card : ℝ)) =
          ∑ x ∈ All5, ∑ n ∈ A,
            if x.1.1 * x.1.2 * x.2.1 * x.2.2.1 * x.2.2.2 ∣ n then (1 : ℝ) else 0 := by
      have hcard_eq : ∀ d : ℕ, ((A.filter (fun n ↦ d ∣ n)).card : ℝ) =
          ∑ n ∈ A, if d ∣ n then (1 : ℝ) else 0 := fun d ↦ by
        simp [Finset.sum_boole]
      simp_rw [hcard_eq]
      dsimp only [All5, BadMR]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun d_lo _ ↦ ?_
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_filter]
    rw [hrewrite, Finset.sum_comm]
    have hsplit_A :
        (∑ n ∈ A, ∑ x ∈ All5, if x.1.1 * x.1.2 * x.2.1 * x.2.2.1 * x.2.2.2 ∣ n then (1 : ℝ) else 0) =
          ∑ n ∈ A_bad, ∑ x ∈ All5,
            if x.1.1 * x.1.2 * x.2.1 * x.2.2.1 * x.2.2.2 ∣ n then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not A (fun n ↦ ∃ p ∈ (z + 1).primesBelow \ z₀.primesBelow, p ^ 2 ∣ n)]
      have hzero :
          (∑ n ∈ A.filter (fun n ↦ ¬ ∃ p ∈ (z + 1).primesBelow \ z₀.primesBelow, p ^ 2 ∣ n),
            ∑ x ∈ All5, if x.1.1 * x.1.2 * x.2.1 * x.2.2.1 * x.2.2.2 ∣ n then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun x hx ↦ ?_
        rw [if_neg]
        intro hdvd
        have hnot := (Finset.mem_filter.mp hn).2
        apply hnot
        have hx1 := Finset.mem_product.mp hx
        have hx2 := Finset.mem_product.mp hx1.2
        have hmr := Finset.mem_filter.mp hx2.2
        have hm := (Finset.mem_product.mp hmr.1).1
        set m := x.2.2.1
        set r := x.2.2.2
        set p := (Nat.gcd m r).minFac
        have hp_prime : p.Prime := Nat.minFac_prime hmr.2
        have hp_dvd : p ∣ Nat.gcd m r := Nat.minFac_dvd _
        have hp_m : p ∣ m := hp_dvd.trans (Nat.gcd_dvd_left m r)
        have hp_r : p ∣ r := hp_dvd.trans (Nat.gcd_dvd_right m r)
        obtain ⟨hm1, _, _, hm_pf⟩ := hSm m hm
        have hp_pf : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_m, by omega⟩
        obtain ⟨hp_ge, hp_lt⟩ := hm_pf p hp_pf
        refine ⟨p, Finset.mem_sdiff.mpr ⟨Nat.mem_primesBelow.mpr ⟨by omega, hp_prime⟩,
          fun hpz0 ↦ by have := (Nat.mem_primesBelow.mp hpz0).1; omega⟩, ?_⟩
        have hpp_mr : p ^ 2 ∣ m * r := by
          rw [sq]; exact Nat.mul_dvd_mul hp_m hp_r
        have hmr_all : m * r ∣ x.1.1 * x.1.2 * x.2.1 * x.2.2.1 * x.2.2.2 :=
          ⟨x.1.1 * x.1.2 * x.2.1, by ring⟩
        exact hpp_mr.trans (hmr_all.trans hdvd)
      rw [hzero, add_zero]
    rw [hsplit_A]
    have hterm_n : ∀ n ∈ A_bad,
        (∑ x ∈ All5, if x.1.1 * x.1.2 * x.2.1 * x.2.2.1 * x.2.2.2 ∣ n then (1 : ℝ) else 0) ≤
          N_div ^ 5 := by
      intro n hn
      have hnA : n ∈ A := (Finset.mem_filter.mp hn).1
      have hn_pos : n ≠ 0 := by have := (Finset.mem_Ioc.mp hnA).1; omega
      have hcard_le :
          ((All5.filter (fun x ↦ x.1.1 * x.1.2 * x.2.1 * x.2.2.1 * x.2.2.2 ∣ n)).card : ℝ) ≤
            (n.divisors.card : ℝ) ^ 5 := by
        have hinj :
            (All5.filter (fun x ↦ x.1.1 * x.1.2 * x.2.1 * x.2.2.1 * x.2.2.2 ∣ n)).card ≤
              (n.divisors ×ˢ (n.divisors ×ˢ (n.divisors ×ˢ (n.divisors ×ˢ n.divisors)))).card := by
          refine Finset.card_le_card_of_injOn
            (fun x : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) ↦ (x.1.1, (x.1.2, (x.2.1, (x.2.2.1, x.2.2.2))))) ?_
            (fun x₁ _ x₂ _ h ↦ by
              rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
              rcases Prod.ext_iff.mp h2 with ⟨h21, h3⟩
              rcases Prod.ext_iff.mp h3 with ⟨h31, h4⟩
              rcases Prod.ext_iff.mp h4 with ⟨h41, h42⟩
              exact Prod.ext (Prod.ext h1 h21) (Prod.ext h31 (Prod.ext h41 h42)))
          intro x hx
          have hdvd := (Finset.mem_filter.mp hx).2
          have hq1 : x.1.1 ∈ n.divisors := Nat.mem_divisors.mpr
            ⟨dvd_trans ⟨x.1.2 * x.2.1 * x.2.2.1 * x.2.2.2, by ring⟩ hdvd, hn_pos⟩
          have hq2 : x.1.2 ∈ n.divisors := Nat.mem_divisors.mpr
            ⟨dvd_trans ⟨x.1.1 * x.2.1 * x.2.2.1 * x.2.2.2, by ring⟩ hdvd, hn_pos⟩
          have hdlo : x.2.1 ∈ n.divisors := Nat.mem_divisors.mpr
            ⟨dvd_trans ⟨x.1.1 * x.1.2 * x.2.2.1 * x.2.2.2, by ring⟩ hdvd, hn_pos⟩
          have hm : x.2.2.1 ∈ n.divisors := Nat.mem_divisors.mpr
            ⟨dvd_trans ⟨x.1.1 * x.1.2 * x.2.1 * x.2.2.2, by ring⟩ hdvd, hn_pos⟩
          have hr : x.2.2.2 ∈ n.divisors := Nat.mem_divisors.mpr
            ⟨dvd_trans ⟨x.1.1 * x.1.2 * x.2.1 * x.2.2.1, by ring⟩ hdvd, hn_pos⟩
          exact Finset.mem_product.mpr ⟨hq1, Finset.mem_product.mpr
            ⟨hq2, Finset.mem_product.mpr ⟨hdlo, Finset.mem_product.mpr ⟨hm, hr⟩⟩⟩⟩
        simp only [Finset.card_product] at hinj
        have hinj' : ((All5.filter (fun x ↦ x.1.1 * x.1.2 * x.2.1 * x.2.2.1 * x.2.2.2 ∣ n)).card : ℝ) ≤
            (n.divisors.card : ℝ) ^ 5 := by
          exact_mod_cast (hinj.trans_eq (by ring))
        exact hinj'
      calc
        (∑ x ∈ All5, if x.1.1 * x.1.2 * x.2.1 * x.2.2.1 * x.2.2.2 ∣ n then (1 : ℝ) else 0)
          = ((All5.filter (fun x ↦ x.1.1 * x.1.2 * x.2.1 * x.2.2.1 * x.2.2.2 ∣ n)).card : ℝ) := by
              simp [Finset.sum_boole]
        _ ≤ (n.divisors.card : ℝ) ^ 5 := hcard_le
        _ ≤ N_div ^ 5 := pow_le_pow_left₀ (by positivity) (hdiv n hnA) 5
    calc
      (∑ n ∈ A_bad, ∑ x ∈ All5, if x.1.1 * x.1.2 * x.2.1 * x.2.2.1 * x.2.2.2 ∣ n then (1 : ℝ) else 0)
        ≤ ∑ _n ∈ A_bad, N_div ^ 5 := Finset.sum_le_sum hterm_n
      _ = (A_bad.card : ℝ) * N_div ^ 5 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) * N_div ^ 5 := by
            exact mul_le_mul_of_nonneg_right
              (card_Ioc_exists_prime_sq_dvd_le X H hz₀) (pow_nonneg hNdiv_nn 5)
      _ = N_div ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) := by ring
  have hmain_bd :
      (∑ q ∈ S_ab, ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
          (H : ℝ) / ((q.1 * q.2 * d_lo * m * r : ℕ) : ℝ)) ≤
        (1 + Real.log (K_a : ℝ)) * (1 + Real.log (K_b : ℝ)) *
          (1 + Real.log (D_lo_nat : ℝ)) * ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (D_hi_nat : ℝ)) ^ 2) := by
    have hfactor :
        (∑ q ∈ S_ab, ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
            (H : ℝ) / ((q.1 * q.2 * d_lo * m * r : ℕ) : ℝ)) =
          (∑ q ∈ S_ab, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) *
            (∑ d_lo ∈ S_lo, (1 : ℝ) / (d_lo : ℝ)) *
            (∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
              (H : ℝ) / ((m * r : ℕ) : ℝ)) := by
      have hterm : ∀ q ∈ S_ab, ∀ d_lo ∈ S_lo, ∀ m ∈ S_m, ∀ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
          (H : ℝ) / ((q.1 * q.2 * d_lo * m * r : ℕ) : ℝ) =
            ((1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) * (((1 : ℝ) / (d_lo : ℝ)) *
              ((H : ℝ) / ((m * r : ℕ) : ℝ))) := by
        intro q hq d_lo hdlo m hm r hr
        push_cast; ring
      calc
        ∑ q ∈ S_ab, ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
            (H : ℝ) / ((q.1 * q.2 * d_lo * m * r : ℕ) : ℝ)
          = ∑ q ∈ S_ab, ((1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) *
              ∑ d_lo ∈ S_lo, ((1 : ℝ) / (d_lo : ℝ)) *
                ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
                  (H : ℝ) / ((m * r : ℕ) : ℝ) := by
              simp_rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun d_lo hdlo ↦
                Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun r hr ↦
                  hterm q hq d_lo hdlo m hm r hr
        _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc]
    rw [hfactor]
    have hSab_bd : (∑ q ∈ S_ab, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) ≤
        (1 + Real.log (K_a : ℝ)) * (1 + Real.log (K_b : ℝ)) := by
      have hsub : S_ab ⊆ Finset.Icc 1 K_a ×ˢ Finset.Icc 1 K_b := fun q hq ↦
        Finset.mem_product.mpr (hSab q hq)
      calc
        ∑ q ∈ S_ab, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))
          ≤ ∑ q ∈ Finset.Icc 1 K_a ×ˢ Finset.Icc 1 K_b,
              (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
        _ = (∑ a ∈ Finset.Icc 1 K_a, (1 : ℝ) / (a : ℝ)) *
              (∑ b ∈ Finset.Icc 1 K_b, (1 : ℝ) / (b : ℝ)) := by
              rw [Finset.sum_product, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ by ring
        _ ≤ (1 + Real.log (K_a : ℝ)) * (1 + Real.log (K_b : ℝ)) :=
              mul_le_mul (sum_inv_Icc_le_local hKa1) (sum_inv_Icc_le_local hKb1)
                (Finset.sum_nonneg fun _ _ ↦ by positivity)
                (by have : (1 : ℝ) ≤ (K_a : ℝ) := by exact_mod_cast hKa1
                    linarith [Real.log_nonneg this])
    have hSlo_bd : (∑ d_lo ∈ S_lo, (1 : ℝ) / (d_lo : ℝ)) ≤ 1 + Real.log (D_lo_nat : ℝ) := by
      have hsub : S_lo ⊆ Finset.Icc 1 D_lo_nat := fun d hd ↦ Finset.mem_Icc.mpr (hSlo d hd)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans
        (sum_inv_Icc_le_local hDlo1)
    have hmr_bd :
        (∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
            (H : ℝ) / ((m * r : ℕ) : ℝ)) ≤
          (2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (D_hi_nat : ℝ)) ^ 2 := by
      have hnc := (noncoprime_bilinear_sqf_error_bound (Finset.Ioc X (X + H)) S_m S_r
        (fun n hn ↦ by have := (Finset.mem_Ioc.mp hn).1; omega) hz₀ (Nat.cast_nonneg H)
        hSm hSr).2
      refine hnc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (sum_inv_Icc_le_local hDhi1) 2
    have hKa_nn : 0 ≤ 1 + Real.log (K_a : ℝ) := by
      have : (1 : ℝ) ≤ (K_a : ℝ) := by exact_mod_cast hKa1
      linarith [Real.log_nonneg this]
    have hKb_nn : 0 ≤ 1 + Real.log (K_b : ℝ) := by
      have : (1 : ℝ) ≤ (K_b : ℝ) := by exact_mod_cast hKb1
      linarith [Real.log_nonneg this]
    have hDlo_nn : 0 ≤ 1 + Real.log (D_lo_nat : ℝ) := by
      have : (1 : ℝ) ≤ (D_lo_nat : ℝ) := by exact_mod_cast hDlo1
      linarith [Real.log_nonneg this]
    calc
      (∑ q ∈ S_ab, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) *
          (∑ d_lo ∈ S_lo, (1 : ℝ) / (d_lo : ℝ)) *
          (∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
            (H : ℝ) / ((m * r : ℕ) : ℝ))
        ≤ ((1 + Real.log (K_a : ℝ)) * (1 + Real.log (K_b : ℝ))) *
            (1 + Real.log (D_lo_nat : ℝ)) *
            ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (D_hi_nat : ℝ)) ^ 2) := by
            gcongr
      _ = _ := by ring
  calc
    _ ≤ W_ab * (∑ q ∈ S_ab, ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
            ((A.filter (fun n ↦ q.1 * q.2 * d_lo * m * r ∣ n)).card : ℝ)) +
          W_ab * (∑ q ∈ S_ab, ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
            (H : ℝ) / ((q.1 * q.2 * d_lo * m * r : ℕ) : ℝ)) := htri
    _ ≤ W_ab * (N_div ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ))) +
          W_ab * ((1 + Real.log (K_a : ℝ)) * (1 + Real.log (K_b : ℝ)) *
            (1 + Real.log (D_lo_nat : ℝ)) * ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (D_hi_nat : ℝ)) ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left hact_bd hWab) (mul_le_mul_of_nonneg_left hmain_bd hWab)
    _ = _ := by ring

/-! ### Section 3: Box-Partition Constant Bound & Tuple Factorization Helpers -/

private lemma expBox_constants_bounded {η c_z : ℝ} (hη : 0 < η) (hcz : 0 < c_z)
    (hcz_le : c_z ≤ 1 / 4000) :
    ∃ C_box : ℕ, 1 ≤ C_box ∧
      ∀ᶠ X : ℕ in Filter.atTop,
        let D_hi : ℝ := (X : ℝ) ^ (585 / 1000 : ℝ)
        let z₀ : ℕ := ⌊(X : ℝ) ^ c_z⌋₊
        let z : ℕ := ⌊D_hi ^ (1 / 4 : ℝ)⌋₊
        2 ≤ z₀ ∧ z₀ ≤ z ∧ (z₀ : ℝ) ≤ D_hi ∧
          (1 / 2 : ℝ) * (X : ℝ) ^ c_z ≤ (z₀ : ℝ) ∧
          (z : ℝ) ≤ (X : ℝ) ^ (585 / 4000 : ℝ) ∧
          (expBoxCount z₀ z η + 2) ^ (Nat.floor (Real.log D_hi / Real.log (z₀ : ℝ)) + 1) ≤ C_box := by
  let J_max : ℕ := Nat.ceil (Real.log ((585 / 2000 : ℝ) / c_z) / Real.log (1 + η)) + 1
  let L_max : ℕ := Nat.floor ((585 / 500 : ℝ) / c_z)
  let C_box : ℕ := (J_max + 2) ^ (L_max + 1)
  refine ⟨C_box, Nat.one_le_pow _ _ (by omega), ?_⟩
  have h1 : ∀ᶠ X : ℕ in Filter.atTop, (4 : ℝ) ≤ (X : ℝ) ^ (c_z / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < c_z / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  have h2 : ∀ᶠ X : ℕ in Filter.atTop, (4 : ℝ) ≤ (X : ℝ) :=
    (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop).eventually_ge_atTop 4
  have h3 : ∀ᶠ X : ℕ in Filter.atTop, 2 * (X : ℝ) ^ c_z ≤ (X : ℝ) ^ (585 / 4000 : ℝ) := by
    simpa only [one_mul] using
      eventually_const_mul_rpow_le (A := 2) (B := 1) (by norm_num) (by linarith)
  have h4 : ∀ᶠ X : ℕ in Filter.atTop, (X : ℝ) ^ (c_z / 2) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ c_z := by
    simpa only [one_mul] using
      eventually_const_mul_rpow_le (A := 1) (B := 1 / 2) (by norm_num) (by linarith)
  filter_upwards [h1, h2, h3, h4] with X hXcz4 hX4 hcz_dom hhalf_dom
  intro D_hi z₀ z
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hXcz_ge4 : (4 : ℝ) ≤ (X : ℝ) ^ c_z := by
    have : (4 : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ c_z := hXcz4.trans hhalf_dom
    linarith
  have hz₀_ge4 : (4 : ℝ) ≤ (z₀ : ℝ) + 1 := by
    have := Nat.lt_floor_add_one ((X : ℝ) ^ c_z)
    change (X : ℝ) ^ c_z < (z₀ : ℝ) + 1 at this
    linarith
  have hz₀_ge3 : 3 ≤ z₀ := by
    have hgt : (2 : ℝ) < (z₀ : ℝ) := by linarith
    have : 2 < z₀ := by exact_mod_cast hgt
    omega
  have hz₀_ge2 : 2 ≤ z₀ := by omega
  have hhalf_z₀ : (1 / 2 : ℝ) * (X : ℝ) ^ c_z ≤ (z₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ c_z)
    change (X : ℝ) ^ c_z < (z₀ : ℝ) + 1 at hlt
    have h1_half : (1 : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ c_z := by linarith
    linarith
  have hz₀_rpow_half : (X : ℝ) ^ (c_z / 2) ≤ (z₀ : ℝ) := hhalf_dom.trans hhalf_z₀
  have hDhi_eq : D_hi ^ (1 / 4 : ℝ) = (X : ℝ) ^ (585 / 4000 : ℝ) := by
    dsimp [D_hi]
    rw [← Real.rpow_mul hX_pos.le]
    congr 1; norm_num
  have hz_le : (z : ℝ) ≤ (X : ℝ) ^ (585 / 4000 : ℝ) := by
    dsimp [z]
    rw [hDhi_eq]
    exact Nat.floor_le (by positivity)
  have hz₀_le_z : z₀ ≤ z := by
    have h1 : (z₀ : ℝ) ≤ (X : ℝ) ^ c_z := Nat.floor_le (by positivity)
    have h2 : (X : ℝ) ^ c_z ≤ D_hi ^ (1 / 4 : ℝ) := by
      rw [hDhi_eq]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    exact Nat.le_floor (h1.trans h2)
  have hz₀_le_Dhi : (z₀ : ℝ) ≤ D_hi := by
    have h1 : (z₀ : ℝ) ≤ (X : ℝ) ^ c_z := Nat.floor_le (by positivity)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith))
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hlogz₀_ge : (c_z / 2) * Real.log (X : ℝ) ≤ Real.log (z₀ : ℝ) := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hz₀_rpow_half
    rwa [Real.log_rpow hX_pos] at this
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hlogz_le : Real.log (z : ℝ) ≤ (585 / 4000 : ℝ) * Real.log (X : ℝ) := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have := Real.log_le_log hz_pos hz_le
    rwa [Real.log_rpow hX_pos] at this
  have hratio_z : Real.log (z : ℝ) / Real.log (z₀ : ℝ) ≤ (585 / 2000 : ℝ) / c_z := by
    have h1 : Real.log (z : ℝ) / Real.log (z₀ : ℝ) ≤
        ((585 / 4000 : ℝ) * Real.log (X : ℝ)) / ((c_z / 2) * Real.log (X : ℝ)) := by
      refine (div_le_div_iff₀ hlogz₀_pos (by positivity)).mpr ?_
      have hlogz_nn : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z))
      calc
        Real.log (z : ℝ) * ((c_z / 2) * Real.log (X : ℝ))
          ≤ ((585 / 4000 : ℝ) * Real.log (X : ℝ)) * ((c_z / 2) * Real.log (X : ℝ)) :=
              mul_le_mul_of_nonneg_right hlogz_le (by positivity)
        _ ≤ ((585 / 4000 : ℝ) * Real.log (X : ℝ)) * Real.log (z₀ : ℝ) :=
              mul_le_mul_of_nonneg_left hlogz₀_ge (by positivity)
    refine h1.trans_eq ?_
    field_simp [hlogX_pos.ne', hcz.ne']
    ring
  have hratio_D : Real.log D_hi / Real.log (z₀ : ℝ) ≤ (585 / 500 : ℝ) / c_z := by
    have hlogD : Real.log D_hi = (585 / 1000 : ℝ) * Real.log (X : ℝ) := by
      dsimp [D_hi]; rw [Real.log_rpow hX_pos]
    have h1 : Real.log D_hi / Real.log (z₀ : ℝ) ≤
        ((585 / 1000 : ℝ) * Real.log (X : ℝ)) / ((c_z / 2) * Real.log (X : ℝ)) := by
      rw [hlogD]
      refine (div_le_div_iff₀ hlogz₀_pos (by positivity)).mpr ?_
      exact mul_le_mul_of_nonneg_left hlogz₀_ge (by positivity)
    refine h1.trans_eq ?_
    field_simp [hlogX_pos.ne', hcz.ne']
    ring
  have hJ_le : expBoxCount z₀ z η ≤ J_max := by
    dsimp [expBoxCount, J_max]
    have hz₀_le_z_r : (z₀ : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz₀_le_z
    have hratio_pos : 0 < Real.log (z : ℝ) / Real.log (z₀ : ℝ) :=
      div_pos (lt_of_lt_of_le hlogz₀_pos (Real.log_le_log (by positivity) hz₀_le_z_r)) hlogz₀_pos
    have hlog1η_pos : 0 < Real.log (1 + η) := Real.log_pos (by linarith)
    have harg : Real.log (Real.log (z : ℝ) / Real.log (z₀ : ℝ)) / Real.log (1 + η) ≤
        Real.log ((585 / 2000 : ℝ) / c_z) / Real.log (1 + η) :=
      div_le_div_of_nonneg_right (Real.log_le_log hratio_pos hratio_z) hlog1η_pos.le
    exact Nat.add_le_add_right (Nat.ceil_mono harg) 1
  have hL_le : Nat.floor (Real.log D_hi / Real.log (z₀ : ℝ)) ≤ L_max :=
    Nat.floor_mono hratio_D
  have hpow_le : (expBoxCount z₀ z η + 2) ^ (Nat.floor (Real.log D_hi / Real.log (z₀ : ℝ)) + 1) ≤ C_box :=
    (Nat.pow_le_pow_left (by omega : expBoxCount z₀ z η + 2 ≤ J_max + 2) _).trans
      (Nat.pow_le_pow_right (by omega : 1 ≤ J_max + 2) (by omega))
  exact ⟨hz₀_ge2, hz₀_le_z, hz₀_le_Dhi, hhalf_z₀, hz_le, hpow_le⟩

private lemma riBoxLower_tuple_sq_lt {z₀ z : ℕ} {η D_hi : ℝ}
    (hz₀ : 2 ≤ z₀) (hz : z₀ ≤ z) (hη : 0 < η) (hη_le : η ≤ 1 / 100)
    (hD_gt1 : 1 < D_hi) (hz_le : (z : ℝ) ≤ D_hi ^ (1 / 4 : ℝ))
    {T : List ℕ} (hT : ∀ j ∈ T, 1 ≤ j ∧ j ≤ expBoxCount z₀ z η) :
    ∀ j ∈ T, (expBoxBound z₀ z η j) ^ 2 < D_hi := by
  set J := expBoxCount z₀ z η
  have hz₀_gt1 : (1 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 1 < z₀)
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos hz₀_gt1
  have hlogz_pos : 0 < Real.log (z : ℝ) :=
    lt_of_lt_of_le hlogz₀_pos (Real.log_le_log (by positivity) (by exact_mod_cast hz))
  have h1η_gt1 : (1 : ℝ) < 1 + η := by linarith
  have hlog1η_pos : 0 < Real.log (1 + η) := Real.log_pos h1η_gt1
  have hJ_lt : (J : ℝ) < Real.log (Real.log (z : ℝ) / Real.log (z₀ : ℝ)) / Real.log (1 + η) + 2 := by
    dsimp [J, expBoxCount]
    push_cast
    have hceil := Nat.ceil_lt_add_one (a := Real.log (Real.log (z : ℝ) / Real.log (z₀ : ℝ)) / Real.log (1 + η))
      (div_nonneg (Real.log_nonneg ((one_le_div hlogz₀_pos).mpr
        (Real.log_le_log (by positivity) (by exact_mod_cast hz)))) hlog1η_pos.le)
    linarith
  have h1η_J_le : (1 + η) ^ J ≤ (Real.log (z : ℝ) / Real.log (z₀ : ℝ)) * (1 + η) ^ 2 := by
    have hlog_bd : Real.log ((1 + η) ^ J) ≤
        Real.log ((Real.log (z : ℝ) / Real.log (z₀ : ℝ)) * (1 + η) ^ 2) := by
      rw [Real.log_pow, Real.log_mul (div_pos hlogz_pos hlogz₀_pos).ne' (by positivity),
        Real.log_pow]
      push_cast
      have hmul := mul_le_mul_of_nonneg_right hJ_lt.le hlog1η_pos.le
      calc
        (J : ℝ) * Real.log (1 + η)
          ≤ (Real.log (Real.log (z : ℝ) / Real.log (z₀ : ℝ)) / Real.log (1 + η) + 2) *
              Real.log (1 + η) := hmul
        _ = Real.log (Real.log (z : ℝ) / Real.log (z₀ : ℝ)) + 2 * Real.log (1 + η) := by
              field_simp [hlog1η_pos.ne']
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_bd
  have hBJ_bd : expBoxBound z₀ z η J ≤ D_hi ^ ((1 + η) ^ 2 / 4 : ℝ) := by
    have hJ1 : 1 ≤ J := by dsimp [J, expBoxCount]; omega
    have hB_eq : expBoxBound z₀ z η J = (z₀ : ℝ) ^ ((1 + η) ^ J) := by
      unfold expBoxBound
      rw [if_neg (by omega), if_pos le_rfl]
      rfl
    rw [hB_eq]
    have hz₀_rpow : (z₀ : ℝ) ^ (Real.log (z : ℝ) / Real.log (z₀ : ℝ)) = (z : ℝ) := by
      rw [Real.rpow_def_of_pos (by positivity)]
      have : Real.log (z₀ : ℝ) * (Real.log (z : ℝ) / Real.log (z₀ : ℝ)) = Real.log (z : ℝ) := by
        field_simp [hlogz₀_pos.ne']
      rw [this, Real.exp_log (by exact_mod_cast (by omega : 0 < z))]
    calc
      (z₀ : ℝ) ^ ((1 + η) ^ J)
        ≤ (z₀ : ℝ) ^ ((Real.log (z : ℝ) / Real.log (z₀ : ℝ)) * (1 + η) ^ 2) :=
            Real.rpow_le_rpow_of_exponent_le hz₀_gt1.le h1η_J_le
      _ = ((z₀ : ℝ) ^ (Real.log (z : ℝ) / Real.log (z₀ : ℝ))) ^ ((1 + η) ^ 2) := by
            rw [Real.rpow_mul (by positivity)]
      _ = (z : ℝ) ^ ((1 + η) ^ 2) := by rw [hz₀_rpow]
      _ ≤ (D_hi ^ (1 / 4 : ℝ)) ^ ((1 + η) ^ 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hz_le (by positivity)
      _ = D_hi ^ ((1 + η) ^ 2 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by linarith)]
            congr 1; ring
  have hB_mono := (expBox_properties hz₀ hz hη).1
  have hB_ge := (expBox_properties hz₀ hz hη).2.1
  intro j hj
  have hj_le : j ≤ J := (hT j hj).2
  have hBj_le : expBoxBound z₀ z η j ≤ D_hi ^ ((1 + η) ^ 2 / 4 : ℝ) :=
    (hB_mono hj_le).trans hBJ_bd
  have hexp_lt : ((1 + η) ^ 2 / 4 : ℝ) * 2 < 1 := by nlinarith
  calc
    (expBoxBound z₀ z η j) ^ 2
      ≤ (D_hi ^ ((1 + η) ^ 2 / 4 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by linarith [hB_ge j]) hBj_le 2
    _ = D_hi ^ (((1 + η) ^ 2 / 4 : ℝ) * 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          congr 1
    _ < D_hi ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hD_gt1 hexp_lt
    _ = D_hi := Real.rpow_one D_hi

private lemma boxTupleSet_coprime_rough_eq {D : ℝ} {z₀ z : ℕ}
    {idx : ℕ → ℕ} {T T_A T_B : List ℕ} {c : ℕ}
    (_hc : 1 ≤ c)
    (hT_rough : ∀ d ∈ boxTupleSet ⌊D⌋₊ idx T, ∀ p ∈ d.primeFactors, z₀ ≤ p ∧ p < z)
    (hfac : ∀ f : ℕ → ℝ, (c : ℝ) * ∑ d ∈ boxTupleSet ⌊D⌋₊ idx T, f d =
      ∑ m ∈ boxTupleSet ⌊D⌋₊ idx T_A,
        ∑ r ∈ (boxTupleSet ⌊D⌋₊ idx T_B).filter (Nat.Coprime m ·), f (m * r)) :
    let S_m := (boxTupleSet ⌊D⌋₊ idx T_A).filter (fun m ↦ ∀ p ∈ m.primeFactors, z₀ ≤ p ∧ p < z)
    let S_r := (boxTupleSet ⌊D⌋₊ idx T_B).filter (fun r ↦ ∀ p ∈ r.primeFactors, z₀ ≤ p ∧ p < z)
    ∀ f : ℕ → ℝ,
      (c : ℝ) * ∑ d ∈ boxTupleSet ⌊D⌋₊ idx T, f d =
        ∑ m ∈ S_m, ∑ r ∈ S_r.filter (Nat.Coprime m ·), f (m * r) := by
  intro S_m S_r f
  let g : ℕ → ℝ := fun d ↦ if (∀ p ∈ d.primeFactors, z₀ ≤ p ∧ p < z) then 0 else 1
  have hg_zero : ∑ m ∈ boxTupleSet ⌊D⌋₊ idx T_A,
      ∑ r ∈ (boxTupleSet ⌊D⌋₊ idx T_B).filter (Nat.Coprime m ·), g (m * r) = 0 := by
    rw [← hfac g]
    have hT0 : ∑ d ∈ boxTupleSet ⌊D⌋₊ idx T, g d = 0 :=
      Finset.sum_eq_zero fun d hd ↦ if_pos (hT_rough d hd)
    rw [hT0, mul_zero]
  have hmr_rough : ∀ m ∈ boxTupleSet ⌊D⌋₊ idx T_A,
      ∀ r ∈ (boxTupleSet ⌊D⌋₊ idx T_B).filter (Nat.Coprime m ·),
      ∀ p ∈ (m * r).primeFactors, z₀ ≤ p ∧ p < z := by
    have houter := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦
      Finset.sum_nonneg fun r _ ↦ by dsimp [g]; split_ifs <;> norm_num)).mp hg_zero
    intro m hm r hr
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ by
      dsimp [g]; split_ifs <;> norm_num)).mp (houter m hm) r hr
    by_contra hnot
    dsimp [g] at hinner
    rw [if_neg hnot] at hinner
    norm_num at hinner
  rw [hfac f]
  have hSm_eq : ∀ m ∈ boxTupleSet ⌊D⌋₊ idx T_A,
      (∑ r ∈ (boxTupleSet ⌊D⌋₊ idx T_B).filter (Nat.Coprime m ·), f (m * r)) =
        if (∀ p ∈ m.primeFactors, z₀ ≤ p ∧ p < z) then
          ∑ r ∈ S_r.filter (Nat.Coprime m ·), f (m * r) else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    split_ifs with hm_r
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext r
      simp only [S_r, Finset.mem_filter]
      constructor
      · rintro ⟨hr, hcop⟩
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
        refine ⟨⟨hr, fun p hp ↦ ?_⟩, hcop⟩
        exact hmr_rough m hm r (Finset.mem_filter.mpr ⟨hr, hcop⟩) p
          (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
            dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hp).2.1 m, Nat.mul_ne_zero (by omega) (by omega)⟩)
      · rintro ⟨⟨hr, _⟩, hcop⟩
        exact ⟨hr, hcop⟩
    · refine Finset.sum_eq_zero fun r hr ↦ ?_
      exfalso
      apply hm_r
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
      intro p hp
      exact hmr_rough m hm r hr p
        (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
          dvd_mul_of_dvd_left (Nat.mem_primeFactors.mp hp).2.1 r, Nat.mul_ne_zero (by omega) (by omega)⟩)
  calc
    ∑ m ∈ boxTupleSet ⌊D⌋₊ idx T_A,
        ∑ r ∈ (boxTupleSet ⌊D⌋₊ idx T_B).filter (Nat.Coprime m ·), f (m * r)
      = ∑ m ∈ boxTupleSet ⌊D⌋₊ idx T_A,
          if (∀ p ∈ m.primeFactors, z₀ ≤ p ∧ p < z) then
            ∑ r ∈ S_r.filter (Nat.Coprime m ·), f (m * r) else 0 :=
          Finset.sum_congr rfl hSm_eq
    _ = ∑ m ∈ S_m, ∑ r ∈ S_r.filter (Nat.Coprime m ·), f (m * r) := by
          dsimp only [S_m]
          rw [Finset.sum_filter]

private lemma tuple_discrepancy_level_point585
    {X₀_bil : ℕ} {C_bil : ℝ}
    (hbil : ∀ (X : ℕ), X₀_bil ≤ X →
      ∀ (M₁ M₂ R K₁ K₂ : ℕ) (α β : ℕ → ℝ) (C_a C_b : ℝ),
        1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ → 1 ≤ R →
        (M₂ : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) →
        (R : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) →
        (M₁ : ℝ) * (R : ℝ) ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ) →
        0 ≤ C_a → 0 ≤ C_b →
        (∀ m ∈ Finset.Ico M₁ M₂, |α m| ≤ C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) →
        (∀ r ∈ Finset.Ico R (2 * R), |β r| ≤ C_b * (X : ℝ) ^ (1 / 1000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
        |∑ m ∈ Finset.Ico M₁ M₂,
            ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
              α m * β r *
                ((((Finset.Ioc X (X + H)).filter (fun n ↦ m * r ∣ n)).card : ℝ) -
                  (H : ℝ) / ((m * r : ℕ) : ℝ))| ≤
          C_bil * C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ))
    {X z₀ z P_max D_lo_nat : ℕ} {D_P M₀ R₀ C_div2 N_div : ℝ}
    (hX : X₀_bil ≤ X) (hX1 : 1 ≤ X)
    (hz₀ : 2 ≤ z₀) (hz : z₀ ≤ z)
    (hDP1 : 1 ≤ D_P) (hM₀ : 1 ≤ M₀) (hR₀ : 1 ≤ R₀) (_hMR : M₀ * R₀ = D_P)
    (hPmax1 : 1 ≤ P_max) (hDlo1 : 1 ≤ D_lo_nat)
    (hMmax_X : (⌊(P_max : ℝ) * (D_lo_nat : ℝ) * M₀⌋₊ : ℝ) + 1 ≤ (X : ℝ) ^ (375 / 1000 : ℝ))
    (hRmax_X : R₀ ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hMR_X : (P_max : ℝ) * (D_lo_nat : ℝ) * M₀ * R₀ ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ))
    (hCdiv2 : 0 ≤ C_div2) (hNdiv_nn : 0 ≤ N_div)
    (hdiv_m' : ∀ m' ∈ Finset.Icc 1 ⌊(P_max : ℝ) * (D_lo_nat : ℝ) * M₀⌋₊,
      (m'.divisors.card : ℝ) ^ 2 ≤ C_div2 * (X : ℝ) ^ (1 / 1000 : ℝ))
    (hdiv_n : ∀ n ∈ Finset.Ioc X (X + (⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1)),
      (n.divisors.card : ℝ) ≤ N_div)
    (S_p : Finset ℕ) (w_p : ℕ → ℝ)
    (hSp : ∀ p ∈ S_p, 1 ≤ p ∧ p ≤ P_max)
    (hwp : ∀ p ∈ S_p, |w_p p| ≤ 1)
    (S_lo : Finset ℕ) (hSlo : ∀ d ∈ S_lo, 1 ≤ d ∧ d ≤ D_lo_nat)
    (idx : ℕ → ℕ) (T T_A T_B : List ℕ) (c : ℕ) (hc : 1 ≤ c)
    (hm_le : ∀ m ∈ boxTupleSet ⌊D_P⌋₊ idx T_A, (m : ℝ) ≤ M₀)
    (hr_le : ∀ r ∈ boxTupleSet ⌊D_P⌋₊ idx T_B, (r : ℝ) ≤ R₀)
    (hT_rough : ∀ d ∈ boxTupleSet ⌊D_P⌋₊ idx T, ∀ p ∈ d.primeFactors, z₀ ≤ p ∧ p < z)
    (hfac : ∀ f : ℕ → ℝ, (c : ℝ) * ∑ d ∈ boxTupleSet ⌊D_P⌋₊ idx T, f d =
      ∑ m ∈ boxTupleSet ⌊D_P⌋₊ idx T_A,
        ∑ r ∈ (boxTupleSet ⌊D_P⌋₊ idx T_B).filter (Nat.Coprime m ·), f (m * r)) :
    let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
    let M_max : ℕ := ⌊(P_max : ℝ) * (D_lo_nat : ℝ) * M₀⌋₊
    let R_max : ℕ := ⌊R₀⌋₊
    let D_hi_nat : ℕ := ⌊D_P⌋₊
    |∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
        (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
          ((((Finset.Ioc X (X + H)).filter (fun n ↦ p * d_lo * d_hi ∣ n)).card : ℝ) -
            (H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ))| ≤
      ((Nat.log 2 M_max + 1 : ℕ) : ℝ) * ((Nat.log 2 R_max + 1 : ℕ) : ℝ) *
        C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) +
      (N_div ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
        (1 + Real.log (P_max : ℝ)) * (1 + Real.log (1 : ℝ)) * (1 + Real.log (D_lo_nat : ℝ)) *
          ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (D_hi_nat : ℝ)) ^ 2)) := by
  intro H M_max R_max D_hi_nat
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hH1 : 1 ≤ H := by dsimp [H]; omega
  have hD_hi1 : 1 ≤ D_hi_nat := Nat.le_floor hDP1
  have hMmax1 : 1 ≤ M_max := by
    dsimp [M_max]
    have h12 : (1 : ℝ) ≤ (P_max : ℝ) * (D_lo_nat : ℝ) := by
      exact_mod_cast Nat.mul_pos hPmax1 hDlo1
    exact Nat.le_floor (one_le_mul_of_one_le_of_one_le h12 hM₀)
  have hRmax1 : 1 ≤ R_max := Nat.le_floor hR₀
  let A := Finset.Ioc X (X + H)
  let Δ : ℕ → ℝ := fun k ↦ ((A.filter (fun n ↦ k ∣ n)).card : ℝ) - (H : ℝ) / (k : ℝ)
  let S_m := (boxTupleSet ⌊D_P⌋₊ idx T_A).filter (fun m ↦ ∀ p ∈ m.primeFactors, z₀ ≤ p ∧ p < z)
  let S_r := (boxTupleSet ⌊D_P⌋₊ idx T_B).filter (fun r ↦ ∀ p ∈ r.primeFactors, z₀ ≤ p ∧ p < z)
  have hSm_prop : ∀ m ∈ S_m,
      1 ≤ m ∧ m ≤ D_hi_nat ∧ Squarefree m ∧ ∀ p ∈ m.primeFactors, z₀ ≤ p ∧ p < z := by
    intro m hm
    have h1 := Finset.mem_filter.mp hm
    have h2 := Finset.mem_filter.mp h1.1
    have h3 := Finset.mem_Icc.mp h2.1
    exact ⟨h3.1, h3.2, h2.2.1, h1.2⟩
  have hSr_prop : ∀ r ∈ S_r,
      1 ≤ r ∧ r ≤ D_hi_nat ∧ Squarefree r ∧ ∀ p ∈ r.primeFactors, z₀ ≤ p ∧ p < z := by
    intro r hr
    have h1 := Finset.mem_filter.mp hr
    have h2 := Finset.mem_filter.mp h1.1
    have h3 := Finset.mem_Icc.mp h2.1
    exact ⟨h3.1, h3.2, h2.2.1, h1.2⟩
  have hm_sub : ∀ m ∈ S_m, (m : ℝ) ≤ M₀ := fun m hm ↦
    hm_le m (Finset.mem_filter.mp hm).1
  have hr_sub : ∀ r ∈ S_r, (r : ℝ) ≤ R₀ := fun r hr ↦
    hr_le r (Finset.mem_filter.mp hr).1
  have hc_real : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hstep1 :
      (c : ℝ) * (∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
          (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
            Δ (p * d_lo * d_hi)) =
        (∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
              (ArithmeticFunction.moebius r : ℝ) * Δ (p * d_lo * m * r)) -
        (∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ m ∈ S_m,
            ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
                (ArithmeticFunction.moebius r : ℝ) * Δ (p * d_lo * m * r)) := by
    have hinner : ∀ p d_lo : ℕ,
        (c : ℝ) * (∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
              Δ (p * d_lo * d_hi)) =
          (∑ m ∈ S_m, ∑ r ∈ S_r,
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
                (ArithmeticFunction.moebius r : ℝ) * Δ (p * d_lo * m * r)) -
          (∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
                (ArithmeticFunction.moebius r : ℝ) * Δ (p * d_lo * m * r)) := by
      intro p d_lo
      have hcb := boxTupleSet_coprime_rough_eq hc hT_rough hfac
        (fun d_hi ↦ (ArithmeticFunction.moebius d_lo : ℝ) *
          (ArithmeticFunction.moebius d_hi : ℝ) * Δ (p * d_lo * d_hi))
      rw [hcb]
      have hcop_eq :
          (∑ m ∈ S_m, ∑ r ∈ S_r.filter (Nat.Coprime m ·),
              (ArithmeticFunction.moebius d_lo : ℝ) *
                (ArithmeticFunction.moebius (m * r) : ℝ) * Δ (p * d_lo * (m * r))) =
            ∑ m ∈ S_m, ∑ r ∈ S_r.filter (Nat.Coprime m ·),
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
                (ArithmeticFunction.moebius r : ℝ) * Δ (p * d_lo * m * r) := by
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
        have hcop : Nat.Coprime m r := (Finset.mem_filter.mp hr).2
        have hμmul : (ArithmeticFunction.moebius (m * r) : ℝ) =
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) := by
          exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
        rw [hμmul, show p * d_lo * (m * r) = p * d_lo * m * r by ring]
        ring
      rw [hcop_eq]
      have hsplit_r : ∀ m : ℕ,
          (∑ r ∈ S_r.filter (Nat.Coprime m ·),
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
                (ArithmeticFunction.moebius r : ℝ) * Δ (p * d_lo * m * r)) =
            (∑ r ∈ S_r,
                (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
                  (ArithmeticFunction.moebius r : ℝ) * Δ (p * d_lo * m * r)) -
            (∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
                (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
                  (ArithmeticFunction.moebius r : ℝ) * Δ (p * d_lo * m * r)) := by
        intro m
        have := Finset.sum_filter_add_sum_filter_not S_r (Nat.Coprime m ·)
          (fun r ↦ (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
            (ArithmeticFunction.moebius r : ℝ) * Δ (p * d_lo * m * r))
        linarith
      simp_rw [hsplit_r, Finset.sum_sub_distrib]
    calc
      (c : ℝ) * (∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
          (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
            Δ (p * d_lo * d_hi))
        = ∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo,
            ((c : ℝ) * ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                Δ (p * d_lo * d_hi)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← mul_assoc, mul_comm (c : ℝ) (w_p p), mul_assoc, Finset.mul_sum]
      _ = ∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo,
            ((∑ m ∈ S_m, ∑ r ∈ S_r,
                (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
                  (ArithmeticFunction.moebius r : ℝ) * Δ (p * d_lo * m * r)) -
            (∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
                (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
                  (ArithmeticFunction.moebius r : ℝ) * Δ (p * d_lo * m * r))) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            congr 1
            refine Finset.sum_congr rfl fun d_lo _ ↦ hinner p d_lo
      _ = _ := by
            simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
  have hnc_bd :
      |∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ m ∈ S_m,
          ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
              (ArithmeticFunction.moebius r : ℝ) * Δ (p * d_lo * m * r)| ≤
        N_div ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
          (1 + Real.log (P_max : ℝ)) * (1 + Real.log (1 : ℝ)) * (1 + Real.log (D_lo_nat : ℝ)) *
            ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (D_hi_nat : ℝ)) ^ 2) := by
    let S_ab := S_p.image (fun p ↦ (p, 1))
    let w_ab : ℕ → ℕ → ℝ := fun p _ ↦ w_p p
    have hSab_eq :
        (∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ m ∈ S_m,
            ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
                (ArithmeticFunction.moebius r : ℝ) * Δ (p * d_lo * m * r)) =
          ∑ q ∈ S_ab, ∑ d_lo ∈ S_lo, ∑ m ∈ S_m,
            ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
              w_ab q.1 q.2 * (ArithmeticFunction.moebius d_lo : ℝ) *
                (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                Δ (q.1 * q.2 * d_lo * m * r) := by
      dsimp only [S_ab, w_ab]
      rw [Finset.sum_image (fun a _ b _ h ↦ (Prod.ext_iff.mp h).1)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d_lo _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show p * 1 * d_lo * m * r = p * d_lo * m * r by ring]
      ring
    rw [hSab_eq]
    refine (noncoprime_five_factor_error_bound hH1 hz₀ hz hDlo1 hD_hi1 hPmax1 le_rfl
      (W_ab := (1 : ℝ)) (by norm_num) hNdiv_nn hdiv_n S_ab w_ab
      (fun q hq ↦ by
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        exact ⟨Finset.mem_Icc.mpr (hSp p hp), Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩)
      (fun q hq ↦ by
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        exact hwp p hp)
      S_lo hSlo S_m S_r hSm_prop hSr_prop).trans_eq ?_
    simp only [one_mul, Nat.cast_one]
  have hdecoupled_bd :
      |∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r,
          (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
            (ArithmeticFunction.moebius r : ℝ) * Δ (p * d_lo * m * r)| ≤
        ((Nat.log 2 M_max + 1 : ℕ) : ℝ) * ((Nat.log 2 R_max + 1 : ℕ) : ℝ) *
          C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) := by
    let Triples : Finset (ℕ × ℕ × ℕ) := S_p ×ˢ (S_lo ×ˢ S_m)
    have hmaps : ∀ t ∈ Triples, t.1 * t.2.1 * t.2.2 ∈ Finset.Icc 1 M_max := by
      intro t ht
      have ht1 := Finset.mem_product.mp ht
      have ht2 := Finset.mem_product.mp ht1.2
      have hp := hSp t.1 ht1.1
      have hd := hSlo t.2.1 ht2.1
      have hm1 := (hSm_prop t.2.2 ht2.2).1
      have hm_le_M : (t.2.2 : ℝ) ≤ M₀ := hm_sub t.2.2 ht2.2
      have hle_Mmax : t.1 * t.2.1 * t.2.2 ≤ M_max := by
        refine Nat.le_floor ?_
        push_cast
        have hp_r : (t.1 : ℝ) ≤ (P_max : ℝ) := by exact_mod_cast hp.2
        have hd_r : (t.2.1 : ℝ) ≤ (D_lo_nat : ℝ) := by exact_mod_cast hd.2
        have h12 : (t.1 : ℝ) * (t.2.1 : ℝ) ≤ (P_max : ℝ) * (D_lo_nat : ℝ) :=
          mul_le_mul hp_r hd_r (by positivity) (by positivity)
        exact mul_le_mul h12 hm_le_M (by positivity) (by positivity)
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos hp.1 hd.1) hm1, hle_Mmax⟩
    set α : ℕ → ℝ := fun m' ↦
      ∑ t ∈ Triples.filter (fun t ↦ t.1 * t.2.1 * t.2.2 = m'),
        w_p t.1 * (ArithmeticFunction.moebius t.2.1 : ℝ) * (ArithmeticFunction.moebius t.2.2 : ℝ)
    set β : ℕ → ℝ := fun r ↦ if r ∈ S_r then (ArithmeticFunction.moebius r : ℝ) else 0
    have hrewrite :
        (∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
              (ArithmeticFunction.moebius r : ℝ) * Δ (p * d_lo * m * r)) =
          ∑ m' ∈ Finset.Icc 1 M_max, ∑ r ∈ S_r, α m' * β r * Δ (m' * r) := by
      have h1 :
          (∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r,
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
                (ArithmeticFunction.moebius r : ℝ) * Δ (p * d_lo * m * r)) =
            ∑ t ∈ Triples, (w_p t.1 * (ArithmeticFunction.moebius t.2.1 : ℝ) *
                (ArithmeticFunction.moebius t.2.2 : ℝ)) *
              ∑ r ∈ S_r, (ArithmeticFunction.moebius r : ℝ) * Δ ((t.1 * t.2.1 * t.2.2) * r) := by
        dsimp only [Triples]
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_product]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d_lo _ ↦ Finset.sum_congr rfl fun m _ ↦
          Finset.sum_congr rfl fun r _ ↦ by ring
      rw [h1]
      rw [← Finset.sum_fiberwise_of_maps_to hmaps
        (fun t ↦ (w_p t.1 * (ArithmeticFunction.moebius t.2.1 : ℝ) *
            (ArithmeticFunction.moebius t.2.2 : ℝ)) *
          ∑ r ∈ S_r, (ArithmeticFunction.moebius r : ℝ) * Δ ((t.1 * t.2.1 * t.2.2) * r))]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      have hcongr :
          (∑ t ∈ Triples.filter (fun t ↦ t.1 * t.2.1 * t.2.2 = m'),
              (w_p t.1 * (ArithmeticFunction.moebius t.2.1 : ℝ) *
                  (ArithmeticFunction.moebius t.2.2 : ℝ)) *
                ∑ r ∈ S_r, (ArithmeticFunction.moebius r : ℝ) * Δ ((t.1 * t.2.1 * t.2.2) * r)) =
            ∑ t ∈ Triples.filter (fun t ↦ t.1 * t.2.1 * t.2.2 = m'),
              (w_p t.1 * (ArithmeticFunction.moebius t.2.1 : ℝ) *
                  (ArithmeticFunction.moebius t.2.2 : ℝ)) *
                ∑ r ∈ S_r, β r * Δ (m' * r) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [(Finset.mem_filter.mp ht).2]
        congr 1
        refine Finset.sum_congr rfl fun r hr ↦ by simp [β, hr]
      rw [hcongr, ← Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hrewrite]
    have hα_bd : ∀ m' ∈ Finset.Icc 1 M_max, |α m'| ≤ C_div2 * (X : ℝ) ^ (1 / 1000 : ℝ) := by
      intro m' hm'
      have hm'_pos : m' ≠ 0 := by have := (Finset.mem_Icc.mp hm').1; omega
      have hinj : (Triples.filter (fun t ↦ t.1 * t.2.1 * t.2.2 = m')).card ≤
          (m'.divisors ×ˢ m'.divisors).card := by
        refine Finset.card_le_card_of_injOn (fun t ↦ (t.1, t.2.1)) ?_ ?_
        · intro t ht
          have ht_f := Finset.mem_filter.mp ht
          have h1 : t.1 ∣ m' := ⟨t.2.1 * t.2.2, by rw [← ht_f.2]; ring⟩
          have h2 : t.2.1 ∣ m' := ⟨t.1 * t.2.2, by rw [← ht_f.2]; ring⟩
          exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h1, hm'_pos⟩,
            Nat.mem_divisors.mpr ⟨h2, hm'_pos⟩⟩
        · intro t₁ ht₁ t₂ ht₂ heq
          dsimp only at heq
          have heq1 : t₁.1 = t₂.1 := (Prod.ext_iff.mp heq).1
          have heq2 : t₁.2.1 = t₂.2.1 := (Prod.ext_iff.mp heq).2
          have hf1 := Finset.mem_filter.mp ht₁
          have hf2 := Finset.mem_filter.mp ht₂
          have ht1_m := Finset.mem_product.mp hf1.1
          have ht1_2 := Finset.mem_product.mp ht1_m.2
          have hp1 : 0 < t₁.1 := (hSp t₁.1 ht1_m.1).1
          have hd1 : 0 < t₁.2.1 := (hSlo t₁.2.1 ht1_2.1).1
          have heq3 : t₁.2.2 = t₂.2.2 := by
            have hmul : (t₁.1 * t₁.2.1) * t₁.2.2 = (t₁.1 * t₁.2.1) * t₂.2.2 := by
              rw [hf1.2, ← hf2.2, ← heq1, ← heq2]
            exact Nat.mul_left_cancel (Nat.mul_pos hp1 hd1) hmul
          exact Prod.ext heq1 (Prod.ext heq2 heq3)
      rw [Finset.card_product] at hinj
      have hcard_r : ((Triples.filter (fun t ↦ t.1 * t.2.1 * t.2.2 = m')).card : ℝ) ≤
          (m'.divisors.card : ℝ) ^ 2 := by
        exact_mod_cast (hinj.trans_eq (sq _).symm)
      calc
        |α m'| ≤ ∑ t ∈ Triples.filter (fun t ↦ t.1 * t.2.1 * t.2.2 = m'),
            |w_p t.1 * (ArithmeticFunction.moebius t.2.1 : ℝ) *
              (ArithmeticFunction.moebius t.2.2 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ Triples.filter (fun t ↦ t.1 * t.2.1 * t.2.2 = m'), (1 : ℝ) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have ht_m := Finset.mem_product.mp (Finset.mem_filter.mp ht).1
            have hμ1 : |(ArithmeticFunction.moebius t.2.1 : ℝ)| ≤ 1 := by
              rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := t.2.1)
            have hμ2 : |(ArithmeticFunction.moebius t.2.2 : ℝ)| ≤ 1 := by
              rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := t.2.2)
            rw [abs_mul, abs_mul]
            calc
              |w_p t.1| * |(ArithmeticFunction.moebius t.2.1 : ℝ)| *
                  |(ArithmeticFunction.moebius t.2.2 : ℝ)|
                ≤ 1 * 1 * 1 := by gcongr; exact hwp t.1 ht_m.1
              _ = 1 := by ring
        _ = ((Triples.filter (fun t ↦ t.1 * t.2.1 * t.2.2 = m')).card : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m'.divisors.card : ℝ) ^ 2 := hcard_r
        _ ≤ C_div2 * (X : ℝ) ^ (1 / 1000 : ℝ) := hdiv_m' m' hm'
    have hβ_bd : ∀ r, |β r| ≤ 1 * (X : ℝ) ^ (1 / 1000 : ℝ) := by
      intro r
      have h1_rpow : (1 : ℝ) ≤ 1 * (X : ℝ) ^ (1 / 1000 : ℝ) := by
        simpa using Real.one_le_rpow hX_ge1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
      dsimp [β]
      split_ifs
      · have hμ : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by
          rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
        exact hμ.trans h1_rpow
      · rw [abs_zero]; positivity
    have hSr_sub : S_r ⊆ Finset.Icc 1 R_max := by
      intro r hr
      exact Finset.mem_Icc.mpr ⟨(hSr_prop r hr).1, Nat.le_floor (hr_sub r hr)⟩
    have hsplit_m :
        (∑ m' ∈ Finset.Icc 1 M_max, ∑ r ∈ S_r, α m' * β r * Δ (m' * r)) =
          ∑ k_m ∈ Finset.range (Nat.log 2 M_max + 1),
            ∑ m' ∈ (Finset.Icc 1 M_max).filter (fun m' ↦ 2 ^ k_m ≤ m' ∧ m' < 2 * 2 ^ k_m),
              ∑ r ∈ S_r, α m' * β r * Δ (m' * r) :=
      sum_subset_Icc_eq_dyadic_blocks hMmax1 (Finset.Icc 1 M_max) Subset.rfl _
    rw [hsplit_m]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hblock_m : ∀ k_m ∈ Finset.range (Nat.log 2 M_max + 1),
        |∑ m' ∈ (Finset.Icc 1 M_max).filter (fun m' ↦ 2 ^ k_m ≤ m' ∧ m' < 2 * 2 ^ k_m),
            ∑ r ∈ S_r, α m' * β r * Δ (m' * r)| ≤
          ((Nat.log 2 R_max + 1 : ℕ) : ℝ) * C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) := by
      intro k_m hk_m
      have hk_m_le : k_m ≤ Nat.log 2 M_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_m)
      set M₁ : ℕ := 2 ^ k_m
      set M₂ : ℕ := min (2 * 2 ^ k_m) (M_max + 1)
      have hM₁_le : M₁ ≤ M_max := Nat.pow_log_le_self 2 (by omega : M_max ≠ 0) |>.trans'
        (Nat.pow_le_pow_right (by norm_num) hk_m_le)
      have hM₁_pos : 1 ≤ M₁ := Nat.one_le_pow _ _ (by norm_num)
      have hM₁₂ : M₁ ≤ M₂ := le_min (by omega) (by omega)
      have hM₂_2M₁ : M₂ ≤ 2 * M₁ := min_le_left _ _
      have hm_filt_eq :
          (Finset.Icc 1 M_max).filter (fun m' ↦ 2 ^ k_m ≤ m' ∧ m' < 2 * 2 ^ k_m) =
            Finset.Ico M₁ M₂ := by
        ext m'
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, M₁, M₂, lt_min_iff]
        omega
      rw [hm_filt_eq, Finset.sum_comm]
      have hsplit_r :
          (∑ r ∈ S_r, ∑ m' ∈ Finset.Ico M₁ M₂, α m' * β r * Δ (m' * r)) =
            ∑ k_r ∈ Finset.range (Nat.log 2 R_max + 1),
              ∑ r ∈ S_r.filter (fun r ↦ 2 ^ k_r ≤ r ∧ r < 2 * 2 ^ k_r),
                ∑ m' ∈ Finset.Ico M₁ M₂, α m' * β r * Δ (m' * r) :=
        sum_subset_Icc_eq_dyadic_blocks hRmax1 S_r hSr_sub _
      rw [hsplit_r]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hblock_r : ∀ k_r ∈ Finset.range (Nat.log 2 R_max + 1),
          |∑ r ∈ S_r.filter (fun r ↦ 2 ^ k_r ≤ r ∧ r < 2 * 2 ^ k_r),
              ∑ m' ∈ Finset.Ico M₁ M₂, α m' * β r * Δ (m' * r)| ≤
            C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) := by
        intro k_r hk_r
        have hk_r_le : k_r ≤ Nat.log 2 R_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_r)
        set R : ℕ := 2 ^ k_r
        have hR_le_nat : R ≤ R_max := (Nat.pow_le_pow_right (by norm_num) hk_r_le).trans
          (Nat.pow_log_le_self 2 (by omega : R_max ≠ 0))
        have hR1 : 1 ≤ R := Nat.one_le_pow _ _ (by norm_num)
        have hr_eq :
            (∑ r ∈ S_r.filter (fun r ↦ 2 ^ k_r ≤ r ∧ r < 2 * 2 ^ k_r),
                ∑ m' ∈ Finset.Ico M₁ M₂, α m' * β r * Δ (m' * r)) =
              ∑ m' ∈ Finset.Ico M₁ M₂,
                ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ 0 < m' * r ∧ m' * r ≤ M_max * R_max),
                  α m' * β r * Δ (m' * r) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m' hm' ↦ ?_
          have hm'_i := Finset.mem_Ico.mp hm'
          have hm'_le : m' ≤ M_max := by have : m' < M_max + 1 := lt_of_lt_of_le hm'_i.2 (min_le_right _ _); omega
          have hm'_pos : 0 < m' := by omega
          have hr_zero : ∀ r ∈ Finset.Ico R (2 * R),
              (if r ∈ S_r then α m' * β r * Δ (m' * r) else 0) =
                if 0 < m' * r ∧ m' * r ≤ M_max * R_max then α m' * β r * Δ (m' * r) else 0 := by
            intro r hr
            have hr_i := Finset.mem_Ico.mp hr
            by_cases hrS : r ∈ S_r
            · have hr_le_R : r ≤ R_max := (Finset.mem_Icc.mp (hSr_sub hrS)).2
              have hcond : 0 < m' * r ∧ m' * r ≤ M_max * R_max :=
                ⟨Nat.mul_pos hm'_pos (by omega), Nat.mul_le_mul hm'_le hr_le_R⟩
              rw [if_pos hrS, if_pos hcond]
            · have hβ0 : β r = 0 := by simp [β, hrS]
              rw [if_neg hrS, hβ0, mul_zero, zero_mul, ite_self]
          calc
            ∑ r ∈ S_r.filter (fun r ↦ 2 ^ k_r ≤ r ∧ r < 2 * 2 ^ k_r), α m' * β r * Δ (m' * r)
              = ∑ r ∈ (Finset.Ico R (2 * R)).filter (· ∈ S_r), α m' * β r * Δ (m' * r) := by
                  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
                  ext r
                  simp only [Finset.mem_filter, Finset.mem_Ico, R]
                  tauto
            _ = ∑ r ∈ Finset.Ico R (2 * R), if r ∈ S_r then α m' * β r * Δ (m' * r) else 0 := by
                  rw [← Finset.sum_filter]
            _ = ∑ r ∈ Finset.Ico R (2 * R),
                  if 0 < m' * r ∧ m' * r ≤ M_max * R_max then α m' * β r * Δ (m' * r) else 0 :=
                  Finset.sum_congr rfl hr_zero
            _ = ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ 0 < m' * r ∧ m' * r ≤ M_max * R_max),
                  α m' * β r * Δ (m' * r) := by
                  rw [Finset.sum_filter]
        rw [hr_eq]
        have hM₂_X : (M₂ : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) := by
          have h1 : (M₂ : ℝ) ≤ (M_max : ℝ) + 1 := by exact_mod_cast min_le_right _ _
          exact h1.trans hMmax_X
        have hR_real : (R : ℝ) ≤ R₀ :=
          (by exact_mod_cast hR_le_nat : (R : ℝ) ≤ (R_max : ℝ)).trans (Nat.floor_le (by linarith))
        have hR_X : (R : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) := hR_real.trans hRmax_X
        have hM₁_real : (M₁ : ℝ) ≤ (P_max : ℝ) * (D_lo_nat : ℝ) * M₀ :=
          (by exact_mod_cast hM₁_le : (M₁ : ℝ) ≤ (M_max : ℝ)).trans (Nat.floor_le (by positivity))
        have hM₁R_X : (M₁ : ℝ) * (R : ℝ) ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ) :=
          (mul_le_mul hM₁_real hR_real (by positivity) (by positivity)).trans hMR_X
        have hbil_app := hbil X hX M₁ M₂ R 0 (M_max * R_max) α β C_div2 1
          hM₁_pos hM₁₂ hM₂_2M₁ hR1 hM₂_X hR_X hM₁R_X hCdiv2 (by norm_num)
          (fun m' hm' ↦ hα_bd m' (by
            have hm'_i := Finset.mem_Ico.mp hm'
            have : m' < M_max + 1 := lt_of_lt_of_le hm'_i.2 (min_le_right _ _)
            exact Finset.mem_Icc.mpr ⟨hM₁_pos.trans hm'_i.1, by omega⟩))
          (fun r _ ↦ hβ_bd r)
        simpa [H, A, Δ, mul_one] using hbil_app
      calc
        ∑ k_r ∈ Finset.range (Nat.log 2 R_max + 1),
            |∑ r ∈ S_r.filter (fun r ↦ 2 ^ k_r ≤ r ∧ r < 2 * 2 ^ k_r),
                ∑ m' ∈ Finset.Ico M₁ M₂, α m' * β r * Δ (m' * r)|
          ≤ ∑ _k_r ∈ Finset.range (Nat.log 2 R_max + 1),
              C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) := Finset.sum_le_sum hblock_r
        _ = ((Nat.log 2 R_max + 1 : ℕ) : ℝ) * C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
    calc
      ∑ k_m ∈ Finset.range (Nat.log 2 M_max + 1),
          |∑ m' ∈ (Finset.Icc 1 M_max).filter (fun m' ↦ 2 ^ k_m ≤ m' ∧ m' < 2 * 2 ^ k_m),
              ∑ r ∈ S_r, α m' * β r * Δ (m' * r)|
        ≤ ∑ _k_m ∈ Finset.range (Nat.log 2 M_max + 1),
            ((Nat.log 2 R_max + 1 : ℕ) : ℝ) * C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) :=
            Finset.sum_le_sum hblock_m
      _ = ((Nat.log 2 M_max + 1 : ℕ) : ℝ) * ((Nat.log 2 R_max + 1 : ℕ) : ℝ) *
            C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
  calc
    |∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
        (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
          Δ (p * d_lo * d_hi)|
      ≤ (c : ℝ) * |∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
          (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
            Δ (p * d_lo * d_hi)| := le_mul_of_one_le_left (abs_nonneg _) hc_real
    _ = |(c : ℝ) * (∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
          (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
            Δ (p * d_lo * d_hi))| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (c : ℝ))]
    _ ≤ |∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
              (ArithmeticFunction.moebius r : ℝ) * Δ (p * d_lo * m * r)| +
        |∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ m ∈ S_m,
            ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
                (ArithmeticFunction.moebius r : ℝ) * Δ (p * d_lo * m * r)| := by
          rw [hstep1]; exact abs_sub _ _
    _ ≤ _ := add_le_add hdecoupled_bd hnc_bd

/-! ### Section 4: Unweighted Product-Sieve Remainder Assembly (`A2_04b3.1`) -/

private lemma product_sieve_common_bound
    {X₀_bil : ℕ} {C_bil : ℝ}
    (hbil : ∀ (X : ℕ), X₀_bil ≤ X →
      ∀ (M₁ M₂ R K₁ K₂ : ℕ) (α β : ℕ → ℝ) (C_a C_b : ℝ),
        1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ → 1 ≤ R →
        (M₂ : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) →
        (R : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) →
        (M₁ : ℝ) * (R : ℝ) ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ) →
        0 ≤ C_a → 0 ≤ C_b →
        (∀ m ∈ Finset.Ico M₁ M₂, |α m| ≤ C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) →
        (∀ r ∈ Finset.Ico R (2 * R), |β r| ≤ C_b * (X : ℝ) ^ (1 / 1000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
        |∑ m ∈ Finset.Ico M₁ M₂,
            ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
              α m * β r *
                ((((Finset.Ioc X (X + H)).filter (fun n ↦ m * r ∣ n)).card : ℝ) -
                  (H : ℝ) / ((m * r : ℕ) : ℝ))| ≤
          C_bil * C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ))
    {η c_z : ℝ} (hη : 0 < η)
    {C_div2 C_div5 : ℝ} (hCdiv2 : 0 ≤ C_div2) (hCdiv5 : 0 ≤ C_div5)
    (hdiv_sq : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ^ 2 ≤ C_div2 * (k : ℝ) ^ (1 / 1000 : ℝ))
    (hdiv_5 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div5 * (k : ℝ) ^ (c_z / 12 : ℝ))
    (hcz : 0 < c_z)
    {C_box : ℕ}
    {X : ℕ} (hX : X₀_bil ≤ X) (hX10 : 10 ≤ X)
    (hz₀ : 2 ≤ ⌊(X : ℝ) ^ c_z⌋₊)
    (hz : ⌊(X : ℝ) ^ c_z⌋₊ ≤ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊)
    (hDhi_gt1 : 1 < (X : ℝ) ^ (585 / 1000 : ℝ))
    (hDlo1 : 1 ≤ ⌊(X : ℝ) ^ (5 / 10000 : ℝ)⌋₊)
    (hMmax_X : (⌊(1 : ℝ) * (⌊(X : ℝ) ^ (5 / 10000 : ℝ)⌋₊ : ℝ) * (X : ℝ) ^ (373 / 1000 : ℝ)⌋₊ : ℝ) + 1 ≤
      (X : ℝ) ^ (375 / 1000 : ℝ))
    (hRmax_X : (X : ℝ) ^ (585 / 1000 : ℝ) / (X : ℝ) ^ (373 / 1000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hMR_X : (1 : ℝ) * (⌊(X : ℝ) ^ (5 / 10000 : ℝ)⌋₊ : ℝ) * (X : ℝ) ^ (373 / 1000 : ℝ) *
      ((X : ℝ) ^ (585 / 1000 : ℝ) / (X : ℝ) ^ (373 / 1000 : ℝ)) ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ))
    (S_lo S_hi : Finset ℕ) (hSlo : ∀ d ∈ S_lo, 1 ≤ d ∧ d ≤ ⌊(X : ℝ) ^ (5 / 10000 : ℝ)⌋₊)
    (U_set : Finset (List ℕ)) (hU_c : U_set.card ≤ C_box)
    (hU_eq : (∑ d_hi ∈ S_hi, ∑ d_lo ∈ S_lo,
        (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
          ((((Finset.Ioc X (X + (⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1))).filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ) -
            ((⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1 : ℕ) : ℝ) / ((d_lo * d_hi : ℕ) : ℝ))) =
      ∑ T ∈ U_set, ∑ d_hi ∈ boxTupleSet ⌊(X : ℝ) ^ (585 / 1000 : ℝ)⌋₊
        (expBoxIdx ⌊(X : ℝ) ^ c_z⌋₊ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ η) T, ∑ d_lo ∈ S_lo,
        (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
          ((((Finset.Ioc X (X + (⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1))).filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ) -
            ((⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1 : ℕ) : ℝ) / ((d_lo * d_hi : ℕ) : ℝ)))
    (hU_fact : ∀ T ∈ U_set, T.Pairwise (· ≥ ·) ∧
      (∀ j ∈ T, 1 ≤ j ∧ j ≤ expBoxCount ⌊(X : ℝ) ^ c_z⌋₊ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ η) ∧
      ((∀ i : ℕ, (hi : i < T.length) → i % 2 = 0 →
          ((T.take i).map (expBoxBound ⌊(X : ℝ) ^ c_z⌋₊ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ η)).prod *
            (expBoxBound ⌊(X : ℝ) ^ c_z⌋₊ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ η (T[i]'hi)) ^ 3 <
            (X : ℝ) ^ (585 / 1000 : ℝ)) ∨
        ((∀ j ∈ T, (expBoxBound ⌊(X : ℝ) ^ c_z⌋₊ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ η j) ^ 2 <
            (X : ℝ) ^ (585 / 1000 : ℝ)) ∧
          ∀ i : ℕ, (hi : i < T.length) → i % 2 = 1 →
            ((T.take i).map (expBoxBound ⌊(X : ℝ) ^ c_z⌋₊ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ η)).prod *
              (expBoxBound ⌊(X : ℝ) ^ c_z⌋₊ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ η (T[i]'hi)) ^ 3 <
              (X : ℝ) ^ (585 / 1000 : ℝ)))) :
    let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
    let A : Finset ℕ := Finset.Ioc X (X + H)
    let D_hi : ℝ := (X : ℝ) ^ (585 / 1000 : ℝ)
    let z₀ : ℕ := ⌊(X : ℝ) ^ c_z⌋₊
    let z : ℕ := ⌊D_hi ^ (1 / 4 : ℝ)⌋₊
    |∑ d_lo ∈ S_lo, ∑ d_hi ∈ S_hi,
        (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
          ((((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ) -
            (H : ℝ) / ((d_lo * d_hi : ℕ) : ℝ)))| ≤
      (C_box : ℝ) * (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) +
        ((C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
          (1 + Real.log 1) * (1 + Real.log 1) * (1 + Real.log (X : ℝ)) *
            ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2))) := by
  intro H A D_hi z₀ z
  set D_lo : ℝ := (X : ℝ) ^ (5 / 10000 : ℝ)
  have hX1 : 1 ≤ X := by omega
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  set M₀ : ℝ := (X : ℝ) ^ (373 / 1000 : ℝ)
  set R₀ : ℝ := D_hi / M₀
  have hM₀1 : 1 ≤ M₀ := Real.one_le_rpow hX_ge1 (by norm_num)
  have hR₀1 : 1 ≤ R₀ := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have hMR : M₀ * R₀ = D_hi := mul_div_cancel₀ _ (by positivity)
  obtain ⟨hB_mono, hB_ge, hidx_mono, hidx_range, _, hidx_le, _⟩ := expBox_properties hz₀ hz hη
  set idx := expBoxIdx z₀ z η
  set B := expBoxBound z₀ z η
  rw [Finset.sum_comm, hU_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hT_bd : ∀ T ∈ U_set,
      |∑ d_hi ∈ boxTupleSet ⌊D_hi⌋₊ idx T, ∑ d_lo ∈ S_lo,
          (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
            ((((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ) -
              (H : ℝ) / ((d_lo * d_hi : ℕ) : ℝ)))| ≤
        ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) +
          ((C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
            (1 + Real.log 1) * (1 + Real.log 1) * (1 + Real.log (X : ℝ)) *
              ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2)) := by
    intro T hT
    obtain ⟨hT_pair, hT_j, hT_ri⟩ := hU_fact T hT
    obtain ⟨T_A, T_B, c, _, _, hc1, _, _, hbil_fac⟩ :=
      riBox_tuple_bilinear_factorization hT_pair hB_mono hB_ge
        (lt_trans zero_lt_one hDhi_gt1) hM₀1 hR₀1 hMR hT_ri hidx_mono hidx_le
    obtain ⟨hm_le, hr_le, hfac⟩ := hbil_fac ⌊D_hi⌋₊ le_rfl
    have hT_rough : ∀ d ∈ boxTupleSet ⌊D_hi⌋₊ idx T, ∀ p ∈ d.primeFactors, z₀ ≤ p ∧ p < z := by
      intro d hd p hp
      have hd_m := Finset.mem_filter.mp hd
      have hp_ri : p ∈ riDescPrimes d := by simpa [riDescPrimes] using hp
      have hj_T : idx p ∈ T := by
        rw [← hd_m.2.2]; exact List.mem_map_of_mem hp_ri
      exact (hidx_range p).mp (hT_j (idx p) hj_T)
    have hswap :
        (∑ d_hi ∈ boxTupleSet ⌊D_hi⌋₊ idx T, ∑ d_lo ∈ S_lo,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
              ((((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ) -
                (H : ℝ) / ((d_lo * d_hi : ℕ) : ℝ)))) =
          ∑ p ∈ ({1} : Finset ℕ), (1 : ℝ) * ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_hi⌋₊ idx T,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
              ((((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ) -
                (H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ))) := by
      rw [Finset.sum_singleton, one_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d_lo _ ↦ Finset.sum_congr rfl fun d_hi _ ↦ by
        rw [one_mul]
    rw [hswap]
    have hMmax_le_X : ⌊(1 : ℝ) * (⌊D_lo⌋₊ : ℝ) * M₀⌋₊ ≤ X := by
      have h1 : (⌊(1 : ℝ) * (⌊D_lo⌋₊ : ℝ) * M₀⌋₊ : ℝ) + 1 ≤ (X : ℝ) ^ (375 / 1000 : ℝ) := by
        linarith
      have h2 : (X : ℝ) ^ (375 / 1000 : ℝ) ≤ (X : ℝ) := by
        calc (X : ℝ) ^ (375 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
          _ = (X : ℝ) := Real.rpow_one _
      have hlt := Nat.lt_floor_add_one ((1 : ℝ) * (⌊D_lo⌋₊ : ℝ) * M₀)
      exact Nat.floor_le_of_le (by linarith)
    have hRmax_le_X : ⌊R₀⌋₊ ≤ X := by
      refine Nat.floor_le_of_le ?_
      exact hRmax_X.trans (by
        calc (X : ℝ) ^ (214 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
          _ = (X : ℝ) := Real.rpow_one _)
    have hDhi_le_X : ⌊D_hi⌋₊ ≤ X := by
      refine Nat.floor_le_of_le ?_
      calc D_hi ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    have hDlo_le_X : ⌊D_lo⌋₊ ≤ X := by
      refine Nat.floor_le_of_le ?_
      calc D_lo ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    have hH_le_X : (H : ℝ) ≤ (X : ℝ) := by
      have h1 : (H : ℝ) ≤ 2 * Real.sqrt (X : ℝ) + 1 := by
        dsimp [H]; push_cast
        linarith [Nat.floor_le (by positivity : 0 ≤ 2 * Real.sqrt (X : ℝ))]
      have hX_sq : (X : ℝ) ^ 2 ≥ 9 * (X : ℝ) := by
        have : (9 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 9 ≤ X)
        nlinarith
      have h2s : Real.sqrt (X : ℝ) ≤ (X : ℝ) / 3 := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      have : (10 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX10
      linarith
    have hdiv_n' : ∀ n ∈ Finset.Ioc X (X + (⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1)),
        (n.divisors.card : ℝ) ≤ C_div5 * (2 * (X : ℝ)) ^ (c_z / 12 : ℝ) := by
      intro n hn
      have hn_i := Finset.mem_Ioc.mp hn
      have hn1 : 1 ≤ n := by omega
      have hn_le_2X : (n : ℝ) ≤ 2 * (X : ℝ) := by
        have : (n : ℝ) ≤ (X : ℝ) + (H : ℝ) := by exact_mod_cast hn_i.2
        linarith
      exact (hdiv_5 n hn1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hn_le_2X (div_nonneg hcz.le (by norm_num))) hCdiv5)
    have htup := tuple_discrepancy_level_point585 hbil hX hX1 hz₀ hz
      hDhi_gt1.le hM₀1 hR₀1 hMR le_rfl hDlo1
      (by simpa using hMmax_X) hRmax_X (by simpa using hMR_X)
      hCdiv2 (by positivity)
      (fun m' hm' ↦ by
        have hm'_i := Finset.mem_Icc.mp hm'
        have hm'_X : (m' : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast hm'_i.2.trans (by simpa using hMmax_le_X)
        exact (hdiv_sq m' hm'_i.1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hm'_X (by norm_num)) hCdiv2))
      hdiv_n'
      {1} (fun _ ↦ 1) (fun p hp ↦ by simp at hp; subst hp; exact ⟨le_rfl, le_rfl⟩)
      (fun _ _ ↦ by norm_num) S_lo hSlo idx T T_A T_B c hc1 hm_le hr_le hT_rough hfac
    refine htup.trans ?_
    have hlog_M : ((Nat.log 2 ⌊(1 : ℝ) * (⌊D_lo⌋₊ : ℝ) * M₀⌋₊ + 1 : ℕ) : ℝ) ≤
        ((Nat.log 2 X + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hMmax_le_X)
    have hlog_R : ((Nat.log 2 ⌊R₀⌋₊ + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hRmax_le_X)
    have hlog_Dlo : 1 + Real.log (⌊D_lo⌋₊ : ℝ) ≤ 1 + Real.log (X : ℝ) := by
      have hpos : (0 : ℝ) < (⌊D_lo⌋₊ : ℝ) := by exact_mod_cast hDlo1
      linarith [Real.log_le_log hpos (by exact_mod_cast hDlo_le_X : (⌊D_lo⌋₊ : ℝ) ≤ (X : ℝ))]
    have hlog_Dhi : 1 + Real.log (⌊D_hi⌋₊ : ℝ) ≤ 1 + Real.log (X : ℝ) := by
      have hpos : (0 : ℝ) < (⌊D_hi⌋₊ : ℝ) := by exact_mod_cast (Nat.le_floor hDhi_gt1.le)
      linarith [Real.log_le_log hpos (by exact_mod_cast hDhi_le_X : (⌊D_hi⌋₊ : ℝ) ≤ (X : ℝ))]
    have hCbil_nn : 0 ≤ C_bil := by
      have h1_4 : ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ) := by
        have := Real.one_le_rpow hX_ge1 (by norm_num : (0 : ℝ) ≤ 586 / 1000)
        simp only [Nat.cast_one, one_mul]
        linarith
      have h0 := hbil X hX 1 1 1 0 0 (fun _ ↦ 0) (fun _ ↦ 0) 1 1
        le_rfl le_rfl (by omega) le_rfl (Real.one_le_rpow hX_ge1 (by norm_num))
        (Real.one_le_rpow hX_ge1 (by norm_num)) h1_4
        (by norm_num) (by norm_num)
        (fun _ _ ↦ by rw [abs_zero]; positivity)
        (fun _ _ ↦ by rw [abs_zero]; positivity)
      have h1 : 0 ≤ C_bil * 1 * 1 * (X : ℝ) ^ (498 / 1000 : ℝ) := (abs_nonneg _).trans h0
      exact nonneg_of_mul_nonneg_left (by simpa using h1) (by positivity)
    have hlogDlo_nn : 0 ≤ 1 + Real.log (⌊D_lo⌋₊ : ℝ) := by
      have : (1 : ℝ) ≤ (⌊D_lo⌋₊ : ℝ) := by exact_mod_cast hDlo1
      linarith [Real.log_nonneg this]
    have hlogDhi_nn : 0 ≤ 1 + Real.log (⌊D_hi⌋₊ : ℝ) := by
      have : (1 : ℝ) ≤ (⌊D_hi⌋₊ : ℝ) := by exact_mod_cast (Nat.le_floor hDhi_gt1.le)
      linarith [Real.log_nonneg this]
    have hsq : ((Nat.log 2 ⌊(1 : ℝ) * (⌊D_lo⌋₊ : ℝ) * M₀⌋₊ + 1 : ℕ) : ℝ) *
        ((Nat.log 2 ⌊R₀⌋₊ + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul hlog_M hlog_R (by positivity) (by positivity)
    have hterm_a :
        ((Nat.log 2 ⌊(1 : ℝ) * (⌊D_lo⌋₊ : ℝ) * M₀⌋₊ + 1 : ℕ) : ℝ) *
            ((Nat.log 2 ⌊R₀⌋₊ + 1 : ℕ) : ℝ) * C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) ≤
          ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hsq
        (by positivity : 0 ≤ C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ))
    have hterm_b :
        (1 + Real.log ((1 : ℕ) : ℝ)) * (1 + Real.log (1 : ℝ)) * (1 + Real.log (⌊D_lo⌋₊ : ℝ)) *
            ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (⌊D_hi⌋₊ : ℝ)) ^ 2) ≤
          (1 + Real.log 1) * (1 + Real.log 1) * (1 + Real.log (X : ℝ)) *
            ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2) := by
      simp only [Nat.cast_one, Real.log_one, add_zero, one_mul]
      have hsq_hi : (1 + Real.log (⌊D_hi⌋₊ : ℝ)) ^ 2 ≤ (1 + Real.log (X : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlogDhi_nn hlog_Dhi 2
      gcongr
    exact add_le_add hterm_a (add_le_add le_rfl hterm_b)
  have hRHS_nn : 0 ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) +
      ((C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
        (1 + Real.log 1) * (1 + Real.log 1) * (1 + Real.log (X : ℝ)) *
          ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2)) := by
    have hCbil_nn : 0 ≤ C_bil := by
      have h1_4 : ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ) := by
        have := Real.one_le_rpow hX_ge1 (by norm_num : (0 : ℝ) ≤ 586 / 1000)
        simp only [Nat.cast_one, one_mul]
        linarith
      have h0 := hbil X hX 1 1 1 0 0 (fun _ ↦ 0) (fun _ ↦ 0) 1 1
        le_rfl le_rfl (by omega) le_rfl (Real.one_le_rpow hX_ge1 (by norm_num))
        (Real.one_le_rpow hX_ge1 (by norm_num)) h1_4
        (by norm_num) (by norm_num)
        (fun _ _ ↦ by rw [abs_zero]; positivity)
        (fun _ _ ↦ by rw [abs_zero]; positivity)
      have h1 : 0 ≤ C_bil * 1 * 1 * (X : ℝ) ^ (498 / 1000 : ℝ) := (abs_nonneg _).trans h0
      exact nonneg_of_mul_nonneg_left (by simpa using h1) (by positivity)
    have h1l : 0 ≤ 1 + Real.log (1 : ℝ) := by rw [Real.log_one]; norm_num
    have h1lX : 0 ≤ 1 + Real.log (X : ℝ) := by linarith [Real.log_nonneg hX_ge1]
    refine add_nonneg (by positivity) (add_nonneg (by positivity) ?_)
    exact mul_nonneg (mul_nonneg (mul_nonneg h1l h1l) h1lX) (by positivity)
  calc
    ∑ T ∈ U_set,
        |∑ d_hi ∈ boxTupleSet ⌊D_hi⌋₊ idx T, ∑ d_lo ∈ S_lo,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
              ((((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ) -
                (H : ℝ) / ((d_lo * d_hi : ℕ) : ℝ)))|
      ≤ ∑ _T ∈ U_set,
          (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) +
            ((C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
              (1 + Real.log 1) * (1 + Real.log 1) * (1 + Real.log (X : ℝ)) *
                ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2))) :=
          Finset.sum_le_sum hT_bd
    _ = (U_set.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_box : ℝ) * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hU_c) hRHS_nn

private lemma product_sieve_discrepancy_at_X
    {X₀_bil : ℕ} {C_bil : ℝ}
    (hbil : ∀ (X : ℕ), X₀_bil ≤ X →
      ∀ (M₁ M₂ R K₁ K₂ : ℕ) (α β : ℕ → ℝ) (C_a C_b : ℝ),
        1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ → 1 ≤ R →
        (M₂ : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) →
        (R : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) →
        (M₁ : ℝ) * (R : ℝ) ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ) →
        0 ≤ C_a → 0 ≤ C_b →
        (∀ m ∈ Finset.Ico M₁ M₂, |α m| ≤ C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) →
        (∀ r ∈ Finset.Ico R (2 * R), |β r| ≤ C_b * (X : ℝ) ^ (1 / 1000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
        |∑ m ∈ Finset.Ico M₁ M₂,
            ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
              α m * β r *
                ((((Finset.Ioc X (X + H)).filter (fun n ↦ m * r ∣ n)).card : ℝ) -
                  (H : ℝ) / ((m * r : ℕ) : ℝ))| ≤
          C_bil * C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ))
    {η c_z : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 100) (hcz : 0 < c_z)
    {C_div2 C_div5 : ℝ} (hCdiv2 : 0 ≤ C_div2) (hCdiv5 : 0 ≤ C_div5)
    (hdiv_sq : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ^ 2 ≤ C_div2 * (k : ℝ) ^ (1 / 1000 : ℝ))
    (hdiv_5 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div5 * (k : ℝ) ^ (c_z / 12 : ℝ))
    {C_box : ℕ}
    {X : ℕ} (hX : X₀_bil ≤ X) (hX10 : 10 ≤ X)
    (hz₀ : 2 ≤ ⌊(X : ℝ) ^ c_z⌋₊)
    (hz : ⌊(X : ℝ) ^ c_z⌋₊ ≤ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊)
    (hDhi_gt1 : 1 < (X : ℝ) ^ (585 / 1000 : ℝ))
    (hDlo1 : 1 ≤ ⌊(X : ℝ) ^ (5 / 10000 : ℝ)⌋₊)
    (hz₀_Dhi : (⌊(X : ℝ) ^ c_z⌋₊ : ℝ) ≤ (X : ℝ) ^ (585 / 1000 : ℝ))
    (hz_le : (⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤
      ((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ))
    (hMmax_X : (⌊1 * (⌊(X : ℝ) ^ (5 / 10000 : ℝ)⌋₊ : ℝ) * (X : ℝ) ^ (373 / 1000 : ℝ)⌋₊ : ℝ) + 1 ≤
      (X : ℝ) ^ (375 / 1000 : ℝ))
    (hRmax_X : (X : ℝ) ^ (585 / 1000 : ℝ) / (X : ℝ) ^ (373 / 1000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hMR_X : (1 : ℝ) * (⌊(X : ℝ) ^ (5 / 10000 : ℝ)⌋₊ : ℝ) * (X : ℝ) ^ (373 / 1000 : ℝ) *
      ((X : ℝ) ^ (585 / 1000 : ℝ) / (X : ℝ) ^ (373 / 1000 : ℝ)) ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ))
    (hCbox : (expBoxCount ⌊(X : ℝ) ^ c_z⌋₊ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ η + 2) ^
      (Nat.floor (Real.log ((X : ℝ) ^ (585 / 1000 : ℝ)) / Real.log (⌊(X : ℝ) ^ c_z⌋₊ : ℝ)) + 1) ≤ C_box)
    (S_lo : Finset ℕ) (hSlo : ∀ d ∈ S_lo, 1 ≤ d ∧ d ≤ ⌊(X : ℝ) ^ (5 / 10000 : ℝ)⌋₊)
    (isUpper : Bool) :
    let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
    let A : Finset ℕ := Finset.Ioc X (X + H)
    let D_hi : ℝ := (X : ℝ) ^ (585 / 1000 : ℝ)
    let z₀ : ℕ := ⌊(X : ℝ) ^ c_z⌋₊
    let z : ℕ := ⌊D_hi ^ (1 / 4 : ℝ)⌋₊
    let E : ℕ → ℝ := expBoxUpper z₀ z η
    let S_hi : Finset ℕ := if isUpper then riBoxRoughUpperSet D_hi E z₀ z else riBoxRoughLowerSet D_hi E z₀ z
    |∑ d_lo ∈ S_lo, ∑ d_hi ∈ S_hi,
        (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
          ((((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ) -
            (H : ℝ) / ((d_lo * d_hi : ℕ) : ℝ)))| ≤
      (C_box : ℝ) * (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) +
        ((C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
          (1 + Real.log 1) * (1 + Real.log 1) * (1 + Real.log (X : ℝ)) *
            ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2))) := by
  intro H A D_hi z₀ z E S_hi
  obtain ⟨⟨U, hU_card, hU_prop, hU_sum⟩, ⟨V, hV_card, hV_prop, hV_sum⟩⟩ :=
    riBox_rough_partition_into_boxTuples hz₀ hz hη hz₀_Dhi
  cases isUpper
  · refine product_sieve_common_bound hbil hη hCdiv2 hCdiv5 hdiv_sq hdiv_5 hcz
      hX hX10 hz₀ hz hDhi_gt1 hDlo1 hMmax_X hRmax_X hMR_X S_lo S_hi hSlo V (hV_card.trans hCbox) ?_
      fun T hT ↦ ?_
    · simp only [S_hi, Bool.false_eq_true, ↓reduceIte, riBoxRoughLowerSet]
      exact hV_sum _
    · rcases hV_prop T hT with ⟨h1, _, h3, h4⟩
      exact ⟨h1, h3, Or.inr ⟨riBoxLower_tuple_sq_lt hz₀ hz hη hη_le hDhi_gt1 hz_le h3, h4⟩⟩
  · refine product_sieve_common_bound hbil hη hCdiv2 hCdiv5 hdiv_sq hdiv_5 hcz
      hX hX10 hz₀ hz hDhi_gt1 hDlo1 hMmax_X hRmax_X hMR_X S_lo S_hi hSlo U (hU_card.trans hCbox) ?_
      fun T hT ↦ ?_
    · simp only [S_hi, ↓reduceIte, riBoxRoughUpperSet]
      exact hU_sum _
    · rcases hU_prop T hT with ⟨h1, _, h3, h4⟩
      exact ⟨h1, h3, Or.inl h4⟩

private lemma product_sieve_final_bound
    {X H z₀ z C_box : ℕ} {c_z C_bil C_div2 C_div5 eps K_log α_main C_tot : ℝ}
    (hX2 : (2 : ℝ) ≤ (X : ℝ)) (hcz : 0 < c_z) (hcz_le : c_z ≤ 1 / 4000)
    (heps_pos : 0 < eps) (heps_cz : eps ≤ c_z / 24)
    (hK_log : K_log = 1 / eps)
    (hCbil : 0 ≤ C_bil) (hCdiv2 : 0 ≤ C_div2) (hCdiv5 : 0 ≤ C_div5)
    (hα_lo : 498 / 1000 + 2 * eps ≤ α_main) (hα_hi : 1 / 2 - c_z / 4 ≤ α_main)
    (hCtot : C_tot = (C_box : ℝ) * ((3 * K_log + 2) ^ 2 * C_bil * C_div2 ^ 2 +
      (C_div5 ^ 5 * 2 ^ (5 * c_z / 12) * 16 + C_div5 ^ 5 * 2 ^ (5 * c_z / 12) +
        16 * (1 + K_log) ^ 3)))
    (hz₀_pos : (0 : ℝ) < (z₀ : ℝ)) (hhalf_z₀ : (1 / 2 : ℝ) * (X : ℝ) ^ c_z ≤ (z₀ : ℝ))
    (hz_rpow : (z : ℝ) ≤ (X : ℝ) ^ (585 / 4000 : ℝ))
    (hH_le_4sqrt : (H : ℝ) ≤ 4 * (X : ℝ) ^ (1 / 2 : ℝ))
    (hH_ge_2sqrt : 2 * (X : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ))
    (hkillX : C_tot * (X : ℝ) ^ (α_main + 2 * eps) ≤ (2 / K_log ^ 2) * (X : ℝ) ^ (1 / 2 : ℝ)) :
    (C_box : ℝ) * (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_bil * C_div2 ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) +
      ((C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
        (1 + Real.log 1) * (1 + Real.log 1) * (1 + Real.log (X : ℝ)) *
          ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2))) ≤
      (H : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hK_pos : 0 < K_log := by rw [hK_log]; positivity
  have hlogX_bd : Real.log (X : ℝ) ≤ K_log * (X : ℝ) ^ eps := by
    rw [hK_log]; exact log_le_inv_mul_rpow_local hX_ge1 heps_pos
  have h1logX_bd : 1 + Real.log (X : ℝ) ≤ (1 + K_log) * (X : ℝ) ^ eps := by
    have : (1 : ℝ) ≤ (X : ℝ) ^ eps := Real.one_le_rpow hX_ge1 heps_pos.le
    linarith
  have hNatlog_bd : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ (3 * K_log + 2) * (X : ℝ) ^ eps := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
      have hX_ne : X ≠ 0 := by
        have : 2 ≤ X := by exact_mod_cast hX2
        omega
      exact_mod_cast Nat.pow_log_le_self 2 hX_ne
    have hlog2 : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at this
    have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
      linarith
    have hnl : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (Nat.log 2 X : ℝ) by positivity]
    have h1 : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 2 * K_log * (X : ℝ) ^ eps + 1 := by
      push_cast; linarith
    have h2 : (1 : ℝ) ≤ (X : ℝ) ^ eps := Real.one_le_rpow hX_ge1 heps_pos.le
    have h3 : 2 * K_log * (X : ℝ) ^ eps + 1 ≤ (3 * K_log + 2) * (X : ℝ) ^ eps := by
      nlinarith
    exact h1.trans h3
  have hH_z0 : 2 * (H : ℝ) / (z₀ : ℝ) ≤ 16 * (X : ℝ) ^ (1 / 2 - c_z) := by
    calc
      2 * (H : ℝ) / (z₀ : ℝ)
        ≤ 2 * (4 * (X : ℝ) ^ (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (X : ℝ) ^ c_z) := by
            refine (div_le_div_iff₀ hz₀_pos (by positivity)).mpr ?_
            have hA : 2 * (H : ℝ) ≤ 2 * (4 * (X : ℝ) ^ (1 / 2 : ℝ)) := by linarith
            calc
              2 * (H : ℝ) * ((1 / 2 : ℝ) * (X : ℝ) ^ c_z)
                ≤ 2 * (4 * (X : ℝ) ^ (1 / 2 : ℝ)) * ((1 / 2 : ℝ) * (X : ℝ) ^ c_z) :=
                    mul_le_mul_of_nonneg_right hA (by positivity)
              _ ≤ 2 * (4 * (X : ℝ) ^ (1 / 2 : ℝ)) * (z₀ : ℝ) :=
                    mul_le_mul_of_nonneg_left hhalf_z₀ (by positivity)
      _ = 16 * ((X : ℝ) ^ (1 / 2 : ℝ) / (X : ℝ) ^ c_z) := by ring
      _ = 16 * (X : ℝ) ^ (1 / 2 - c_z) := by rw [← Real.rpow_sub hX_pos]
  have hterm1 : ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_bil * C_div2 ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) ≤
      (3 * K_log + 2) ^ 2 * C_bil * C_div2 ^ 2 * (X : ℝ) ^ α_main := by
    have hsq := pow_le_pow_left₀ (by positivity) hNatlog_bd 2
    have hmul : ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * (C_bil * C_div2 ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ)) ≤
        ((3 * K_log + 2) * (X : ℝ) ^ eps) ^ 2 * (C_bil * C_div2 ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ)) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    have hre : ((3 * K_log + 2) * (X : ℝ) ^ eps) ^ 2 * (C_bil * C_div2 ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ)) =
        (3 * K_log + 2) ^ 2 * C_bil * C_div2 ^ 2 * ((X : ℝ) ^ eps * (X : ℝ) ^ eps * (X : ℝ) ^ (498 / 1000 : ℝ)) := by
      ring
    have hrp : (X : ℝ) ^ eps * (X : ℝ) ^ eps * (X : ℝ) ^ (498 / 1000 : ℝ) =
        (X : ℝ) ^ (498 / 1000 + 2 * eps) := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; congr 1; ring
    have hle_α : (X : ℝ) ^ (498 / 1000 + 2 * eps) ≤ (X : ℝ) ^ α_main :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 hα_lo
    calc
      ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_bil * C_div2 ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ)
        = ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * (C_bil * C_div2 ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ)) := by ring
      _ ≤ _ := hmul
      _ = (3 * K_log + 2) ^ 2 * C_bil * C_div2 ^ 2 * (X : ℝ) ^ (498 / 1000 + 2 * eps) := by
            rw [hre, hrp]
      _ ≤ (3 * K_log + 2) ^ 2 * C_bil * C_div2 ^ 2 * (X : ℝ) ^ α_main :=
            mul_le_mul_of_nonneg_left hle_α (by positivity)
  have hdiv5_pow : (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 =
      C_div5 ^ 5 * 2 ^ (5 * c_z / 12) * (X : ℝ) ^ (5 * c_z / 12) := by
    have h2p : ((2 : ℝ) ^ (c_z / 12 : ℝ)) ^ 5 = (2 : ℝ) ^ (5 * c_z / 12 : ℝ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (c_z / 12 : ℝ)) 5, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    have hXp : ((X : ℝ) ^ (c_z / 12 : ℝ)) ^ 5 = (X : ℝ) ^ (5 * c_z / 12 : ℝ) := by
      rw [← Real.rpow_natCast ((X : ℝ) ^ (c_z / 12 : ℝ)) 5, ← Real.rpow_mul hX_pos.le]
      congr 1; push_cast; ring
    rw [mul_pow, Real.mul_rpow (by positivity) (by positivity), mul_pow, h2p, hXp]
    ring
  have hterm2 : (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) ≤
      (C_div5 ^ 5 * 2 ^ (5 * c_z / 12) * 16 + C_div5 ^ 5 * 2 ^ (5 * c_z / 12)) * (X : ℝ) ^ α_main := by
    have hsum : 2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ) ≤ 16 * (X : ℝ) ^ (1 / 2 - c_z) + (X : ℝ) ^ (585 / 4000 : ℝ) :=
      add_le_add hH_z0 hz_rpow
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5)
    rw [hdiv5_pow] at hmul
    have h1 : (X : ℝ) ^ (5 * c_z / 12) * (X : ℝ) ^ (1 / 2 - c_z) ≤ (X : ℝ) ^ α_main := by
      rw [← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    have h2 : (X : ℝ) ^ (5 * c_z / 12) * (X : ℝ) ^ (585 / 4000 : ℝ) ≤ (X : ℝ) ^ α_main := by
      rw [← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    calc
      (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ))
        = C_div5 ^ 5 * 2 ^ (5 * c_z / 12) * (X : ℝ) ^ (5 * c_z / 12) *
            (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) := by rw [hdiv5_pow]
      _ ≤ C_div5 ^ 5 * 2 ^ (5 * c_z / 12) * (X : ℝ) ^ (5 * c_z / 12) *
            (16 * (X : ℝ) ^ (1 / 2 - c_z) + (X : ℝ) ^ (585 / 4000 : ℝ)) := hmul
      _ = C_div5 ^ 5 * 2 ^ (5 * c_z / 12) * 16 * ((X : ℝ) ^ (5 * c_z / 12) * (X : ℝ) ^ (1 / 2 - c_z)) +
            C_div5 ^ 5 * 2 ^ (5 * c_z / 12) * ((X : ℝ) ^ (5 * c_z / 12) * (X : ℝ) ^ (585 / 4000 : ℝ)) := by ring
      _ ≤ C_div5 ^ 5 * 2 ^ (5 * c_z / 12) * 16 * (X : ℝ) ^ α_main +
            C_div5 ^ 5 * 2 ^ (5 * c_z / 12) * (X : ℝ) ^ α_main := by gcongr
      _ = _ := by ring
  have hterm3 : (1 + Real.log 1) * (1 + Real.log 1) * (1 + Real.log (X : ℝ)) *
        ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2) ≤
      16 * (1 + K_log) ^ 3 * (X : ℝ) ^ α_main := by
    rw [Real.log_one, add_zero, one_mul, one_mul]
    have hcube : (1 + Real.log (X : ℝ)) ^ 3 ≤ ((1 + K_log) * (X : ℝ) ^ eps) ^ 3 :=
      pow_le_pow_left₀ (by have := Real.log_nonneg hX_ge1; linarith) h1logX_bd 3
    have hrp : (X : ℝ) ^ (1 / 2 - c_z) * ((X : ℝ) ^ eps) ^ 3 ≤ (X : ℝ) ^ α_main := by
      rw [← Real.rpow_natCast ((X : ℝ) ^ eps), ← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by push_cast; linarith)
    calc
      (1 + Real.log (X : ℝ)) * ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2)
        = (2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 3 := by ring
      _ ≤ (16 * (X : ℝ) ^ (1 / 2 - c_z)) * ((1 + K_log) * (X : ℝ) ^ eps) ^ 3 :=
            mul_le_mul hH_z0 hcube (by positivity) (by positivity)
      _ = 16 * (1 + K_log) ^ 3 * ((X : ℝ) ^ (1 / 2 - c_z) * ((X : ℝ) ^ eps) ^ 3) := by ring
      _ ≤ 16 * (1 + K_log) ^ 3 * (X : ℝ) ^ α_main := mul_le_mul_of_nonneg_left hrp (by positivity)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hCtot_nn : 0 ≤ C_tot := by rw [hCtot]; positivity
  have hkill_sq : C_tot * (X : ℝ) ^ α_main * (Real.log (X : ℝ)) ^ 2 ≤ (H : ℝ) := by
    have hsq : (Real.log (X : ℝ)) ^ 2 ≤ (K_log * (X : ℝ) ^ eps) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg hX_ge1) hlogX_bd 2
    have h1 : C_tot * (X : ℝ) ^ α_main * (Real.log (X : ℝ)) ^ 2 ≤
        K_log ^ 2 * (C_tot * (X : ℝ) ^ (α_main + 2 * eps)) := by
      have hm := mul_le_mul_of_nonneg_left hsq (mul_nonneg hCtot_nn (Real.rpow_nonneg hX_pos.le α_main))
      have he : (X : ℝ) ^ α_main * ((X : ℝ) ^ eps) ^ 2 = (X : ℝ) ^ (α_main + 2 * eps) := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ eps), ← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos]
        push_cast; congr 1; ring
      calc
        C_tot * (X : ℝ) ^ α_main * (Real.log (X : ℝ)) ^ 2
          ≤ C_tot * (X : ℝ) ^ α_main * (K_log * (X : ℝ) ^ eps) ^ 2 := hm
        _ = K_log ^ 2 * (C_tot * ((X : ℝ) ^ α_main * ((X : ℝ) ^ eps) ^ 2)) := by ring
        _ = K_log ^ 2 * (C_tot * (X : ℝ) ^ (α_main + 2 * eps)) := by rw [he]
    have h2 : K_log ^ 2 * (C_tot * (X : ℝ) ^ (α_main + 2 * eps)) ≤
        K_log ^ 2 * ((2 / K_log ^ 2) * (X : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hkillX (by positivity)
    have h3 : K_log ^ 2 * ((2 / K_log ^ 2) * (X : ℝ) ^ (1 / 2 : ℝ)) = 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      field_simp [hK_pos.ne']
    exact h1.trans (h2.trans (h3.trans_le hH_ge_2sqrt))
  rw [le_div_iff₀ (sq_pos_of_pos hlogX_pos)]
  calc
    (C_box : ℝ) * (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_bil * C_div2 ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) +
        ((C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
          (1 + Real.log 1) * (1 + Real.log 1) * (1 + Real.log (X : ℝ)) *
            ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2))) * (Real.log (X : ℝ)) ^ 2
      ≤ (C_box : ℝ) * ((3 * K_log + 2) ^ 2 * C_bil * C_div2 ^ 2 * (X : ℝ) ^ α_main +
          ((C_div5 ^ 5 * 2 ^ (5 * c_z / 12) * 16 + C_div5 ^ 5 * 2 ^ (5 * c_z / 12)) * (X : ℝ) ^ α_main +
            16 * (1 + K_log) ^ 3 * (X : ℝ) ^ α_main)) * (Real.log (X : ℝ)) ^ 2 := by
          gcongr
    _ = C_tot * (X : ℝ) ^ α_main * (Real.log (X : ℝ)) ^ 2 := by rw [hCtot]; ring
    _ ≤ (H : ℝ) := hkill_sq

/-- **A2_04b3.1 (Unweighted Product-Sieve Remainder Bound at Level `D_hi = X^{0.585}`)**:
For any fixed `η ∈ (0, 1/100]` and `c_z ∈ (0, 1/4000]`, all three product-sieve discrepancy sums
for `A = Finset.Ioc X (X + ⌊2√X⌋₊ + 1)` are eventually `≤ H / (log X)^2`. -/
theorem eventually_product_sieve_discrepancy_level_point585
    {η c_z : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 100)
    (hcz : 0 < c_z) (hcz_le : c_z ≤ 1 / 4000) :
    ∀ᶠ X : ℕ in Filter.atTop,
      let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
      let A : Finset ℕ := Finset.Ioc X (X + H)
      let D_lo : ℝ := (X : ℝ) ^ (5 / 10000 : ℝ)
      let D_hi : ℝ := (X : ℝ) ^ (585 / 1000 : ℝ)
      let z₀ : ℕ := ⌊(X : ℝ) ^ c_z⌋₊
      let z : ℕ := ⌊D_hi ^ (1 / 4 : ℝ)⌋₊
      let E : ℕ → ℝ := expBoxUpper z₀ z η
      |∑ d_lo ∈ riLowerSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_hi E z₀ z,
          (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
            ((((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ) -
              (H : ℝ) / ((d_lo * d_hi : ℕ) : ℝ)))| ≤ (H : ℝ) / (Real.log (X : ℝ)) ^ 2 ∧
      |∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughLowerSet D_hi E z₀ z,
          (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
            ((((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ) -
              (H : ℝ) / ((d_lo * d_hi : ℕ) : ℝ)))| ≤ (H : ℝ) / (Real.log (X : ℝ)) ^ 2 ∧
      |∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_hi E z₀ z,
          (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
            ((((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ) -
              (H : ℝ) / ((d_lo * d_hi : ℕ) : ℝ)))| ≤ (H : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨X₀_bil, C_bil, _, hCbil_pos, hbil⟩ := exists_bilinear_discrepancy_level_point585
  obtain ⟨C_div2, hCdiv2_ge1, hdiv2⟩ :=
    card_divisors_le_const_mul_rpow_of_pos (ε := 1 / 2000) (by norm_num)
  obtain ⟨C_div5, hCdiv5_ge1, hdiv5⟩ :=
    card_divisors_le_const_mul_rpow_of_pos (ε := c_z / 12) (by positivity)
  obtain ⟨C_box, hCbox1, hbox_ev⟩ := expBox_constants_bounded hη hcz hcz_le
  have hdiv_sq : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ^ 2 ≤ C_div2 ^ 2 * (k : ℝ) ^ (1 / 1000 : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    calc
      (k.divisors.card : ℝ) ^ 2 ≤ (C_div2 * (k : ℝ) ^ (1 / 2000 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hdiv2 k hk) 2
      _ = C_div2 ^ 2 * ((k : ℝ) ^ (1 / 2000 : ℝ) * (k : ℝ) ^ (1 / 2000 : ℝ)) := by ring
      _ = C_div2 ^ 2 * (k : ℝ) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_add hk_pos]; congr 2; norm_num
  have hX_bil : ∀ᶠ X : ℕ in Filter.atTop, max X₀_bil 10 ≤ X :=
    Filter.eventually_ge_atTop _
  have hDlo_ge1 : ∀ᶠ X : ℕ in Filter.atTop, (1 : ℝ) ≤ (X : ℝ) ^ (5 / 10000 : ℝ) := by
    filter_upwards [(tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop).eventually_ge_atTop 1] with X hX
    exact Real.one_le_rpow hX (by norm_num)
  have hDhi_gt1 : ∀ᶠ X : ℕ in Filter.atTop, (1 : ℝ) < (X : ℝ) ^ (585 / 1000 : ℝ) := by
    filter_upwards [(tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop).eventually_ge_atTop 2] with X hX
    exact Real.one_lt_rpow (by linarith : (1 : ℝ) < (X : ℝ)) (by norm_num)
  have hMmax_ev : ∀ᶠ X : ℕ in Filter.atTop,
      (X : ℝ) ^ (3735 / 10000 : ℝ) + 1 ≤ (X : ℝ) ^ (375 / 1000 : ℝ) := by
    have ha := eventually_const_mul_rpow_le (A := 1) (B := 1 / 2)
      (α := 3735 / 10000) (β := 375 / 1000) (by norm_num) (by norm_num)
    have hb := eventually_const_mul_rpow_le (A := 1) (B := 1 / 2)
      (α := 0) (β := 375 / 1000) (by norm_num) (by norm_num)
    filter_upwards [ha, hb] with X h1 h2
    simp only [one_mul, Real.rpow_zero] at h1 h2
    linarith
  set eps : ℝ := min (1 / 10000 : ℝ) (c_z / 24)
  have heps_pos : 0 < eps := lt_min (by norm_num) (by positivity)
  have heps_le : eps ≤ 1 / 10000 := min_le_left _ _
  have heps_cz : eps ≤ c_z / 24 := min_le_right _ _
  set K_log : ℝ := 1 / eps
  set C_tot : ℝ :=
    (C_box : ℝ) * ((3 * K_log + 2) ^ 2 * C_bil * C_div2 ^ 2 +
      (C_div5 ^ 5 * 2 ^ (5 * c_z / 12) * 16 + C_div5 ^ 5 * 2 ^ (5 * c_z / 12) +
        16 * (1 + K_log) ^ 3))
  set α_main : ℝ := max (498 / 1000 + 2 * eps) (1 / 2 - c_z / 4)
  have hα_lt : α_main + 2 * eps < 1 / 2 := by
    by_cases h : (498 / 1000 + 2 * eps : ℝ) ≤ 1 / 2 - c_z / 4
    · rw [show α_main = 1 / 2 - c_z / 4 from max_eq_right h]
      linarith
    · rw [show α_main = 498 / 1000 + 2 * eps from max_eq_left (le_of_not_ge h)]
      linarith
  have hkill := eventually_const_mul_rpow_le (A := C_tot) (B := 2 / K_log ^ 2)
    (α := α_main + 2 * eps) (β := 1 / 2) (by positivity) hα_lt
  filter_upwards [hX_bil, hbox_ev, hDlo_ge1, hDhi_gt1, hMmax_ev, hkill,
    (tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop).eventually_ge_atTop 2] with
    X hX hbox hDlo1 hDhi1 hMmax hkillX hX2
  intro H A D_lo D_hi z₀ z E
  rcases hbox with ⟨hz₀, hz, hz₀_Dhi, hhalf_z₀, hz_rpow, hCbox⟩
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hz_le : (z : ℝ) ≤ D_hi ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hMmax_X : (⌊1 * (⌊D_lo⌋₊ : ℝ) * (X : ℝ) ^ (373 / 1000 : ℝ)⌋₊ : ℝ) + 1 ≤
      (X : ℝ) ^ (375 / 1000 : ℝ) := by
    have h1 : (⌊1 * (⌊D_lo⌋₊ : ℝ) * (X : ℝ) ^ (373 / 1000 : ℝ)⌋₊ : ℝ) ≤
        D_lo * (X : ℝ) ^ (373 / 1000 : ℝ) := by
      refine (Nat.floor_le (by positivity)).trans ?_
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
    have h2 : D_lo * (X : ℝ) ^ (373 / 1000 : ℝ) = (X : ℝ) ^ (3735 / 10000 : ℝ) := by
      dsimp [D_lo]; rw [← Real.rpow_add hX_pos]; congr 1; norm_num
    linarith
  have hRmax_X : D_hi / (X : ℝ) ^ (373 / 1000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) := by
    have heq : D_hi / (X : ℝ) ^ (373 / 1000 : ℝ) = (X : ℝ) ^ (212 / 1000 : ℝ) := by
      dsimp [D_hi]
      rw [← Real.rpow_sub hX_pos]
      congr 1; norm_num
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have hMR_X : (1 : ℝ) * (⌊D_lo⌋₊ : ℝ) * (X : ℝ) ^ (373 / 1000 : ℝ) *
      (D_hi / (X : ℝ) ^ (373 / 1000 : ℝ)) ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ) := by
    have h1 : (⌊D_lo⌋₊ : ℝ) ≤ D_lo := Nat.floor_le (by positivity)
    calc
      (1 : ℝ) * (⌊D_lo⌋₊ : ℝ) * (X : ℝ) ^ (373 / 1000 : ℝ) *
          (D_hi / (X : ℝ) ^ (373 / 1000 : ℝ))
        = (⌊D_lo⌋₊ : ℝ) * D_hi := by
            have : (0 : ℝ) < (X : ℝ) ^ (373 / 1000 : ℝ) := by positivity
            field_simp [this.ne']
      _ ≤ D_lo * D_hi := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (X : ℝ) ^ (5855 / 10000 : ℝ) := by
            dsimp [D_lo, D_hi]; rw [← Real.rpow_add hX_pos]; congr 1; norm_num
      _ ≤ 1 * (X : ℝ) ^ (586 / 1000 : ℝ) := by
            rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      _ ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ) := by
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hpair := fun S_lo hSlo isUp ↦
    product_sieve_discrepancy_at_X hbil hη hη_le hcz (by positivity) (by linarith : 0 ≤ C_div5)
      hdiv_sq hdiv5 (le_trans (le_max_left _ _) hX) (by omega)
      hz₀ hz hDhi1 (Nat.le_floor hDlo1) hz₀_Dhi hz_le hMmax_X hRmax_X hMR_X hCbox
      S_lo hSlo isUp
  have hH_le_4sqrt : (H : ℝ) ≤ 4 * (X : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (H : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) + 1 := by
      dsimp [H]; rw [Real.sqrt_eq_rpow]; push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ))]
    have h2 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
    linarith
  have hH_ge_2sqrt : 2 * (X : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) := by
    dsimp [H]; rw [Real.sqrt_eq_rpow]; push_cast
    exact (Nat.lt_floor_add_one _).le
  have hcommon_rhs_bd :
      (C_box : ℝ) * (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_bil * C_div2 ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) +
        ((C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
          (1 + Real.log 1) * (1 + Real.log 1) * (1 + Real.log (X : ℝ)) *
            ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2))) ≤
        (H : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
    product_sieve_final_bound hX2 hcz hcz_le heps_pos heps_cz rfl
      hCbil_pos.le (by linarith : 0 ≤ C_div2) (by linarith : 0 ≤ C_div5)
      (le_max_left _ _) (le_max_right _ _) rfl
      (by exact_mod_cast (by omega : 0 < z₀)) hhalf_z₀ hz_rpow
      hH_le_4sqrt hH_ge_2sqrt hkillX
  have hSlo_lower : ∀ d ∈ riLowerSet D_lo z₀, 1 ≤ d ∧ d ≤ ⌊D_lo⌋₊ := fun d hd ↦ by
    simp only [riLowerSet, Finset.mem_filter, Finset.mem_Icc] at hd
    exact hd.1
  have hSlo_upper : ∀ d ∈ riUpperSet D_lo z₀, 1 ≤ d ∧ d ≤ ⌊D_lo⌋₊ := fun d hd ↦ by
    simp only [riUpperSet, Finset.mem_filter, Finset.mem_Icc] at hd
    exact hd.1
  have hp1 := hpair (riLowerSet D_lo z₀) hSlo_lower true
  have hp2 := hpair (riUpperSet D_lo z₀) hSlo_upper false
  have hp3 := hpair (riUpperSet D_lo z₀) hSlo_upper true
  simp only [↓reduceIte, Bool.false_eq_true] at hp1 hp2 hp3
  exact ⟨hp1.trans hcommon_rhs_bd, hp2.trans hcommon_rhs_bd, hp3.trans hcommon_rhs_bd⟩

/-! ### Section 5: Richert Prime-Twisted Remainder Assembly (`A2_04b3.2`) -/

private lemma richert_low_prime_shell_bound
    {X₀_bil : ℕ} {C_bil : ℝ}
    (hbil : ∀ (X : ℕ), X₀_bil ≤ X →
      ∀ (M₁ M₂ R K₁ K₂ : ℕ) (α β : ℕ → ℝ) (C_a C_b : ℝ),
        1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ → 1 ≤ R →
        (M₂ : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) →
        (R : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) →
        (M₁ : ℝ) * (R : ℝ) ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ) →
        0 ≤ C_a → 0 ≤ C_b →
        (∀ m ∈ Finset.Ico M₁ M₂, |α m| ≤ C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) →
        (∀ r ∈ Finset.Ico R (2 * R), |β r| ≤ C_b * (X : ℝ) ^ (1 / 1000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
        |∑ m ∈ Finset.Ico M₁ M₂,
            ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
              α m * β r *
                ((((Finset.Ioc X (X + H)).filter (fun n ↦ m * r ∣ n)).card : ℝ) -
                  (H : ℝ) / ((m * r : ℕ) : ℝ))| ≤
          C_bil * C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ))
    {η c_z : ℝ} (hη : 0 < η) (hcz : 0 < c_z)
    {C_div2 C_div5 : ℝ} (hCdiv2 : 0 ≤ C_div2) (hCdiv5 : 0 ≤ C_div5)
    (hdiv_sq : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ^ 2 ≤ C_div2 * (k : ℝ) ^ (1 / 1000 : ℝ))
    (hdiv_5 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div5 * (k : ℝ) ^ (c_z / 12 : ℝ))
    {C_box : ℕ}
    {X P_lo P_hi : ℕ} (hX : X₀_bil ≤ X) (hX10 : 10 ≤ X)
    (hz₀ : 2 ≤ ⌊(X : ℝ) ^ c_z⌋₊)
    (hz : ⌊(X : ℝ) ^ c_z⌋₊ ≤ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊)
    (hDlo1 : 1 ≤ ⌊(X : ℝ) ^ (5 / 10000 : ℝ)⌋₊)
    (hPlo_z : ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ≤ P_lo)
    (hPlo_hi : P_lo < P_hi) (hPhi_2 : P_hi ≤ 2 * P_lo)
    (hPhi_y : (P_hi : ℝ) ≤ ((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (100 / 137 : ℝ) + 1)
    (hPhi_cut : (P_hi : ℝ) ≤ (X : ℝ) ^ (372 / 1000 : ℝ))
    (hDP1 : 1 ≤ (X : ℝ) ^ (585 / 1000 : ℝ) / (2 * (P_lo : ℝ)))
    (hz₀_DP : (⌊(X : ℝ) ^ c_z⌋₊ : ℝ) ≤ (X : ℝ) ^ (585 / 1000 : ℝ) / (2 * (P_lo : ℝ)))
    (hMmax_ev : (X : ℝ) ^ (3735 / 10000 : ℝ) + 1 ≤ (X : ℝ) ^ (375 / 1000 : ℝ))
    (hCbox : (expBoxCount ⌊(X : ℝ) ^ c_z⌋₊ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ η + 2) ^
      (Nat.floor (Real.log ((X : ℝ) ^ (585 / 1000 : ℝ)) / Real.log (⌊(X : ℝ) ^ c_z⌋₊ : ℝ)) + 1) ≤ C_box) :
    let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
    let A : Finset ℕ := Finset.Ioc X (X + H)
    let D_lo : ℝ := (X : ℝ) ^ (5 / 10000 : ℝ)
    let D_hi : ℝ := (X : ℝ) ^ (585 / 1000 : ℝ)
    let z₀ : ℕ := ⌊(X : ℝ) ^ c_z⌋₊
    let z : ℕ := ⌊D_hi ^ (1 / 4 : ℝ)⌋₊
    let y : ℝ := D_hi ^ (100 / 137 : ℝ)
    let E : ℕ → ℝ := expBoxUpper z₀ z η
    let D_P : ℝ := D_hi / (2 * (P_lo : ℝ))
    |∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
        (1 - Real.log (p : ℝ) / Real.log y) *
          ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
              ((((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ) -
                (H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ)))| ≤
      (C_box : ℝ) * (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) +
        ((C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
          (1 + Real.log (X : ℝ)) * (1 + Real.log 1) * (1 + Real.log (X : ℝ)) *
            ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2))) := by
  intro H A D_lo D_hi z₀ z y E D_P
  have hX1 : 1 ≤ X := by omega
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hPhi_pos : 0 < P_hi := by omega
  have hPlo_pos : (0 : ℝ) < (P_lo : ℝ) := by exact_mod_cast (by omega : 0 < P_lo)
  have hDP_le_Dhi : D_P ≤ D_hi := by
    have h2P : (1 : ℝ) ≤ 2 * (P_lo : ℝ) := by
      have : (1 : ℝ) ≤ (P_lo : ℝ) := by exact_mod_cast (by omega : 1 ≤ P_lo)
      linarith
    exact div_le_self (by positivity) h2P
  have hDP_Phi : D_P * (P_hi : ℝ) ≤ D_hi := by
    dsimp [D_P]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h2 : (P_hi : ℝ) ≤ 2 * (P_lo : ℝ) := by exact_mod_cast hPhi_2
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  set M₀ : ℝ := min D_P ((X : ℝ) ^ (373 / 1000 : ℝ) / (P_hi : ℝ))
  set R₀ : ℝ := D_P / M₀
  have hM₀1 : 1 ≤ M₀ := by
    refine le_min hDP1 ?_
    rw [le_div_iff₀ (by positivity), one_mul]
    exact hPhi_cut.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
  have hR₀1 : 1 ≤ R₀ := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact min_le_left _ _
  have hMR : M₀ * R₀ = D_P := mul_div_cancel₀ _ (by positivity)
  have hRmax_X : R₀ ≤ (X : ℝ) ^ (214 / 1000 : ℝ) := by
    by_cases hle : D_P ≤ (X : ℝ) ^ (373 / 1000 : ℝ) / (P_hi : ℝ)
    · have hM_eq : M₀ = D_P := min_eq_left hle
      have hR_eq : R₀ = 1 := by dsimp [R₀]; rw [hM_eq, div_self (by positivity)]
      rw [hR_eq]
      exact Real.one_le_rpow hX_ge1 (by norm_num)
    · have hM_eq : M₀ = (X : ℝ) ^ (373 / 1000 : ℝ) / (P_hi : ℝ) :=
        min_eq_right (le_of_not_ge hle)
      have hR_eq : R₀ = D_P * (P_hi : ℝ) / (X : ℝ) ^ (373 / 1000 : ℝ) := by
        dsimp [R₀]; rw [hM_eq]; field_simp
      rw [hR_eq]
      calc
        D_P * (P_hi : ℝ) / (X : ℝ) ^ (373 / 1000 : ℝ)
          ≤ D_hi / (X : ℝ) ^ (373 / 1000 : ℝ) :=
              div_le_div_of_nonneg_right hDP_Phi (by positivity)
        _ = (X : ℝ) ^ (212 / 1000 : ℝ) := by
              dsimp [D_hi]; rw [← Real.rpow_sub hX_pos]; congr 1; norm_num
        _ ≤ (X : ℝ) ^ (214 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have hMmax_X : (⌊(P_hi : ℝ) * (⌊D_lo⌋₊ : ℝ) * M₀⌋₊ : ℝ) + 1 ≤ (X : ℝ) ^ (375 / 1000 : ℝ) := by
    have hM_le : M₀ ≤ (X : ℝ) ^ (373 / 1000 : ℝ) / (P_hi : ℝ) := min_le_right _ _
    have hDlo_le : (⌊D_lo⌋₊ : ℝ) ≤ D_lo := Nat.floor_le (by positivity)
    have hprod : (P_hi : ℝ) * (⌊D_lo⌋₊ : ℝ) * M₀ ≤ (X : ℝ) ^ (3735 / 10000 : ℝ) := by
      calc
        (P_hi : ℝ) * (⌊D_lo⌋₊ : ℝ) * M₀
          ≤ (P_hi : ℝ) * D_lo * ((X : ℝ) ^ (373 / 1000 : ℝ) / (P_hi : ℝ)) := by
              gcongr
        _ = D_lo * (X : ℝ) ^ (373 / 1000 : ℝ) := by
              have : (0 : ℝ) < (P_hi : ℝ) := by positivity
              field_simp [this.ne']
        _ = (X : ℝ) ^ (3735 / 10000 : ℝ) := by
              dsimp [D_lo]; rw [← Real.rpow_add hX_pos]; congr 1; norm_num
    have hfl_nn : 0 ≤ (P_hi : ℝ) * (⌊D_lo⌋₊ : ℝ) * M₀ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_trans zero_le_one hM₀1)
    exact (add_le_add ((Nat.floor_le hfl_nn).trans hprod) le_rfl).trans hMmax_ev
  have hMR_X : (P_hi : ℝ) * (⌊D_lo⌋₊ : ℝ) * M₀ * R₀ ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ) := by
    have hDlo_le : (⌊D_lo⌋₊ : ℝ) ≤ D_lo := Nat.floor_le (by positivity)
    calc
      (P_hi : ℝ) * (⌊D_lo⌋₊ : ℝ) * M₀ * R₀
        = (P_hi : ℝ) * (⌊D_lo⌋₊ : ℝ) * (M₀ * R₀) := by ring
      _ = (⌊D_lo⌋₊ : ℝ) * (D_P * (P_hi : ℝ)) := by rw [hMR]; ring
      _ ≤ D_lo * D_hi := mul_le_mul hDlo_le hDP_Phi (by positivity) (by positivity)
      _ = (X : ℝ) ^ (5855 / 10000 : ℝ) := by
            dsimp [D_lo, D_hi]; rw [← Real.rpow_add hX_pos]; congr 1; norm_num
      _ ≤ 1 * (X : ℝ) ^ (586 / 1000 : ℝ) := by
            rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      _ ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ) := by
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hCbox_DP : (expBoxCount z₀ z η + 2) ^ (Nat.floor (Real.log D_P / Real.log (z₀ : ℝ)) + 1) ≤ C_box := by
    have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
    have hDP_pos : 0 < D_P := zero_lt_one.trans_le hDP1
    have hL_le : Nat.floor (Real.log D_P / Real.log (z₀ : ℝ)) ≤
        Nat.floor (Real.log D_hi / Real.log (z₀ : ℝ)) :=
      Nat.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log hDP_pos hDP_le_Dhi) hlogz₀_pos.le)
    have hL_le' : Nat.floor (Real.log D_P / Real.log (z₀ : ℝ)) + 1 ≤
        Nat.floor (Real.log ((X : ℝ) ^ (585 / 1000 : ℝ)) / Real.log (⌊(X : ℝ) ^ c_z⌋₊ : ℝ)) + 1 := by
      simpa only [D_hi, z₀] using Nat.succ_le_succ hL_le
    exact (Nat.pow_le_pow_right (by omega) hL_le').trans hCbox
  obtain ⟨hB_mono, hB_ge, hidx_mono, hidx_range, _, hidx_le, _⟩ := expBox_properties hz₀ hz hη
  obtain ⟨⟨U, hU_card, hU_prop, hU_sum⟩, _⟩ := riBox_rough_partition_into_boxTuples hz₀ hz hη hz₀_DP
  set idx := expBoxIdx z₀ z η
  set S_p := P_hi.primesBelow \ P_lo.primesBelow
  set w_p : ℕ → ℝ := fun p ↦ 1 - Real.log (p : ℝ) / Real.log y
  set S_lo := riUpperSet D_lo z₀
  have hSlo : ∀ d ∈ S_lo, 1 ≤ d ∧ d ≤ ⌊D_lo⌋₊ := fun d hd ↦ by
    simp only [S_lo, riUpperSet, Finset.mem_filter, Finset.mem_Icc] at hd
    exact hd.1
  have hSp : ∀ p ∈ S_p, 1 ≤ p ∧ p ≤ P_hi := fun p hp ↦ by
    have hp1 := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1)
    exact ⟨hp1.2.one_lt.le, hp1.1.le⟩
  have hwp : ∀ p ∈ S_p, |w_p p| ≤ 1 := by
    intro p hp
    have hp_s := Finset.mem_sdiff.mp hp
    have hp_lt : p < P_hi := (Nat.mem_primesBelow.mp hp_s.1).1
    have hp_ge : P_lo ≤ p := by
      by_contra hnot
      exact hp_s.2 (Nat.mem_primesBelow.mpr ⟨by omega, (Nat.mem_primesBelow.mp hp_s.1).2⟩)
    have hp_ge2 : 2 ≤ p := by omega
    have hy_gt1 : 1 < y := by
      have hy_rpow : y = (X : ℝ) ^ ((585 / 1000 : ℝ) * (100 / 137 : ℝ)) := by
        dsimp [y, D_hi]; rw [← Real.rpow_mul hX_pos.le]
      have : (10 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX10
      rw [hy_rpow]
      exact Real.one_lt_rpow (by linarith) (by norm_num)
    have hlogy_pos : 0 < Real.log y := Real.log_pos hy_gt1
    have hp_le_y : (p : ℝ) ≤ y := by
      have hp_fl : p ≤ ⌊y⌋₊ := by
        have : P_hi ≤ ⌊y⌋₊ + 1 := by
          by_contra hgt
          have h1 : (⌊y⌋₊ + 2 : ℝ) ≤ (P_hi : ℝ) := by exact_mod_cast (by omega : ⌊y⌋₊ + 2 ≤ P_hi)
          have h2 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
          have h3 : (P_hi : ℝ) ≤ y + 1 := hPhi_y
          linarith [h1, h2, h3]
        omega
      exact (by exact_mod_cast hp_fl : (p : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log y := Real.log_le_log (by positivity) hp_le_y
    have hdiv_ge0 : 0 ≤ Real.log (p : ℝ) / Real.log y := div_nonneg hlogp_nn hlogy_pos.le
    have hdiv_le1 : Real.log (p : ℝ) / Real.log y ≤ 1 := (div_le_one hlogy_pos).mpr hlogp_le
    dsimp [w_p]
    rw [abs_le]
    constructor <;> linarith
  have hsum_U :
      (∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
          (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
            ((((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ) -
              (H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ)))) =
        ∑ T ∈ U, ∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
          (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
            ((((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ) -
              (H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ))) := by
    have h1 : ∀ p d_lo : ℕ,
        (∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
              ((((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ) -
                (H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ)))) =
          ∑ T ∈ U, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
              ((((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ) -
                (H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ))) := fun p d_lo ↦
      hU_sum _
    calc
      ∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z, _
        = ∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ T ∈ U, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T, _ := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            congr 1
            refine Finset.sum_congr rfl fun d_lo _ ↦ h1 p d_lo
      _ = ∑ p ∈ S_p, ∑ T ∈ U, w_p p * ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T, _ := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_comm, Finset.mul_sum]
      _ = _ := Finset.sum_comm
  rw [hsum_U]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hT_bd : ∀ T ∈ U,
      |∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
          (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
            ((((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ) -
              (H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ)))| ≤
        ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) +
          ((C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
            (1 + Real.log (X : ℝ)) * (1 + Real.log 1) * (1 + Real.log (X : ℝ)) *
              ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2)) := by
    intro T hT
    rcases hU_prop T hT with ⟨hT_pair, _, hT_j, hT_ri⟩
    obtain ⟨T_A, T_B, c, _, _, hc1, _, _, hbil_fac⟩ :=
      riBox_tuple_bilinear_factorization hT_pair hB_mono hB_ge
        (zero_lt_one.trans_le hDP1) hM₀1 hR₀1 hMR (Or.inl hT_ri) hidx_mono hidx_le
    obtain ⟨hm_le, hr_le, hfac⟩ := hbil_fac ⌊D_P⌋₊ le_rfl
    have hT_rough : ∀ d ∈ boxTupleSet ⌊D_P⌋₊ idx T, ∀ p ∈ d.primeFactors, z₀ ≤ p ∧ p < z := by
      intro d hd p hp
      have hd_m := Finset.mem_filter.mp hd
      have hp_ri : p ∈ riDescPrimes d := by simpa [riDescPrimes] using hp
      have hj_T : idx p ∈ T := by rw [← hd_m.2.2]; exact List.mem_map_of_mem hp_ri
      exact (hidx_range p).mp (hT_j (idx p) hj_T)
    have hMmax_le_X : ⌊(P_hi : ℝ) * (⌊D_lo⌋₊ : ℝ) * M₀⌋₊ ≤ X := by
      have h1 : (⌊(P_hi : ℝ) * (⌊D_lo⌋₊ : ℝ) * M₀⌋₊ : ℝ) + 1 ≤ (X : ℝ) ^ (375 / 1000 : ℝ) := hMmax_X
      have h2 : (X : ℝ) ^ (375 / 1000 : ℝ) ≤ (X : ℝ) := by
        calc (X : ℝ) ^ (375 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
          _ = (X : ℝ) := Real.rpow_one _
      have hlt := Nat.lt_floor_add_one ((P_hi : ℝ) * (⌊D_lo⌋₊ : ℝ) * M₀)
      exact Nat.floor_le_of_le (by linarith)
    have hRmax_le_X : ⌊R₀⌋₊ ≤ X := by
      refine Nat.floor_le_of_le ?_
      exact hRmax_X.trans (by
        calc (X : ℝ) ^ (214 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
          _ = (X : ℝ) := Real.rpow_one _)
    have hDP_le_X : ⌊D_P⌋₊ ≤ X := by
      refine Nat.floor_le_of_le ?_
      refine hDP_le_Dhi.trans ?_
      calc D_hi ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    have hDlo_le_X : ⌊D_lo⌋₊ ≤ X := by
      refine Nat.floor_le_of_le ?_
      calc D_lo ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    have hPhi_le_X : P_hi ≤ X := by
      have h1 : (P_hi : ℝ) ≤ (X : ℝ) ^ (372 / 1000 : ℝ) := hPhi_cut
      have h2 : (X : ℝ) ^ (372 / 1000 : ℝ) ≤ (X : ℝ) := by
        calc (X : ℝ) ^ (372 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
          _ = (X : ℝ) := Real.rpow_one _
      exact_mod_cast h1.trans h2
    have hH_le_X : (H : ℝ) ≤ (X : ℝ) := by
      have h1 : (H : ℝ) ≤ 2 * Real.sqrt (X : ℝ) + 1 := by
        dsimp [H]; push_cast
        exact add_le_add (Nat.floor_le (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) le_rfl
      have h2s : Real.sqrt (X : ℝ) ≤ (X : ℝ) / 3 := by
        rw [Real.sqrt_le_left (div_nonneg hX_pos.le (by norm_num))]
        have hX9 : (9 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 9 ≤ X)
        calc
          (X : ℝ) = (X : ℝ) * 1 := (mul_one _).symm
          _ ≤ (X : ℝ) * ((X : ℝ) / 9) := mul_le_mul_of_nonneg_left (by linarith) hX_pos.le
          _ = ((X : ℝ) / 3) ^ 2 := by ring
      have hX10r : (10 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX10
      calc
        (H : ℝ) ≤ 2 * Real.sqrt (X : ℝ) + 1 := h1
        _ ≤ 2 * ((X : ℝ) / 3) + 1 := by linarith
        _ ≤ (X : ℝ) := by linarith
    have hdiv_n' : ∀ n ∈ Finset.Ioc X (X + (⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1)),
        (n.divisors.card : ℝ) ≤ C_div5 * (2 * (X : ℝ)) ^ (c_z / 12 : ℝ) := by
      intro n hn
      have hn_i := Finset.mem_Ioc.mp hn
      have hn1 : 1 ≤ n := by omega
      have hn_le_2X : (n : ℝ) ≤ 2 * (X : ℝ) := by
        have : (n : ℝ) ≤ (X : ℝ) + (H : ℝ) := by exact_mod_cast hn_i.2
        linarith [hH_le_X]
      exact (hdiv_5 n hn1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le_2X (div_nonneg hcz.le (by norm_num))) hCdiv5)
    have htup := tuple_discrepancy_level_point585 hbil hX hX1 hz₀ hz
      hDP1 hM₀1 hR₀1 hMR hPhi_pos hDlo1
      hMmax_X hRmax_X hMR_X hCdiv2
      (mul_nonneg hCdiv5 (Real.rpow_nonneg (mul_nonneg (by norm_num) hX_pos.le) _))
      (fun m' hm' ↦ by
        have hm'_i := Finset.mem_Icc.mp hm'
        have hm'_X : (m' : ℝ) ≤ (X : ℝ) := by exact_mod_cast hm'_i.2.trans hMmax_le_X
        exact (hdiv_sq m' hm'_i.1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hm'_X (by norm_num)) hCdiv2))
      hdiv_n' S_p w_p hSp hwp S_lo hSlo idx T T_A T_B c hc1 hm_le hr_le hT_rough hfac
    refine htup.trans ?_
    have hlog_M : ((Nat.log 2 ⌊(P_hi : ℝ) * (⌊D_lo⌋₊ : ℝ) * M₀⌋₊ + 1 : ℕ) : ℝ) ≤
        ((Nat.log 2 X + 1 : ℕ) : ℝ) :=
      by exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hMmax_le_X)
    have hlog_R : ((Nat.log 2 ⌊R₀⌋₊ + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) :=
      by exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hRmax_le_X)
    have hlog_P : 1 + Real.log (P_hi : ℝ) ≤ 1 + Real.log (X : ℝ) :=
      add_le_add le_rfl (Real.log_le_log (by exact_mod_cast hPhi_pos) (by exact_mod_cast hPhi_le_X))
    have hDlo_pos : 0 < ⌊D_lo⌋₊ := Nat.lt_of_succ_le hDlo1
    have hDP_nat_pos : 0 < ⌊D_P⌋₊ := Nat.lt_of_succ_le (Nat.le_floor hDP1)
    have hlog_Dlo : 1 + Real.log (⌊D_lo⌋₊ : ℝ) ≤ 1 + Real.log (X : ℝ) :=
      add_le_add le_rfl (Real.log_le_log (by exact_mod_cast hDlo_pos) (by exact_mod_cast hDlo_le_X))
    have hlog_DP : 1 + Real.log (⌊D_P⌋₊ : ℝ) ≤ 1 + Real.log (X : ℝ) :=
      add_le_add le_rfl (Real.log_le_log (by exact_mod_cast hDP_nat_pos) (by exact_mod_cast hDP_le_X))
    have hCbil_nn : 0 ≤ C_bil := by
      have h1_4 : ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ) := by
        have := Real.one_le_rpow hX_ge1 (by norm_num : (0 : ℝ) ≤ 586 / 1000)
        simp only [Nat.cast_one, one_mul]
        linarith
      have h0 := hbil X hX 1 1 1 0 0 (fun _ ↦ 0) (fun _ ↦ 0) 1 1
        le_rfl le_rfl (by omega) le_rfl (Real.one_le_rpow hX_ge1 (by norm_num))
        (Real.one_le_rpow hX_ge1 (by norm_num)) h1_4
        (by norm_num) (by norm_num)
        (fun _ _ ↦ by rw [abs_zero]; positivity)
        (fun _ _ ↦ by rw [abs_zero]; positivity)
      have h1 : 0 ≤ C_bil * 1 * 1 * (X : ℝ) ^ (498 / 1000 : ℝ) := (abs_nonneg _).trans h0
      exact nonneg_of_mul_nonneg_left (by simpa using h1) (Real.rpow_pos_of_pos hX_pos _)
    have hsq : ((Nat.log 2 ⌊(P_hi : ℝ) * (⌊D_lo⌋₊ : ℝ) * M₀⌋₊ + 1 : ℕ) : ℝ) *
        ((Nat.log 2 ⌊R₀⌋₊ + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul hlog_M hlog_R (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hterm_a :
        ((Nat.log 2 ⌊(P_hi : ℝ) * (⌊D_lo⌋₊ : ℝ) * M₀⌋₊ + 1 : ℕ) : ℝ) *
            ((Nat.log 2 ⌊R₀⌋₊ + 1 : ℕ) : ℝ) * C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) ≤
          ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) := by
      have hconst_nn : 0 ≤ C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) :=
        mul_nonneg (mul_nonneg hCbil_nn hCdiv2) (Real.rpow_nonneg hX_pos.le _)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hsq hconst_nn
    have hlogP_nn : 0 ≤ 1 + Real.log (P_hi : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hPhi_pos))
    have hlogDlo_nn : 0 ≤ 1 + Real.log (⌊D_lo⌋₊ : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hDlo_pos))
    have hlogDP_nn : 0 ≤ 1 + Real.log (⌊D_P⌋₊ : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hDP_nat_pos))
    have hterm_b :
        (1 + Real.log (P_hi : ℝ)) * (1 + Real.log (1 : ℝ)) * (1 + Real.log (⌊D_lo⌋₊ : ℝ)) *
            ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (⌊D_P⌋₊ : ℝ)) ^ 2) ≤
          (1 + Real.log (X : ℝ)) * (1 + Real.log 1) * (1 + Real.log (X : ℝ)) *
            ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2) := by
      have hsq_hi : (1 + Real.log (⌊D_P⌋₊ : ℝ)) ^ 2 ≤ (1 + Real.log (X : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlogDP_nn hlog_DP 2
      have h1l : 0 ≤ 1 + Real.log (1 : ℝ) := by rw [Real.log_one]; norm_num
      have hlogX_nn : 0 ≤ 1 + Real.log (X : ℝ) :=
        add_nonneg zero_le_one (Real.log_nonneg hX_ge1)
      have hz₀_nn : (0 : ℝ) ≤ 2 * (H : ℝ) / (z₀ : ℝ) :=
        div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      exact mul_le_mul
        (mul_le_mul (mul_le_mul hlog_P le_rfl h1l hlogX_nn) hlog_Dlo hlogDlo_nn
          (mul_nonneg hlogX_nn h1l))
        (mul_le_mul_of_nonneg_left hsq_hi hz₀_nn)
        (mul_nonneg hz₀_nn (sq_nonneg _))
        (mul_nonneg (mul_nonneg hlogX_nn h1l) hlogX_nn)
    exact add_le_add hterm_a (add_le_add le_rfl hterm_b)
  have hRHS_nn : 0 ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) +
      ((C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
        (1 + Real.log (X : ℝ)) * (1 + Real.log 1) * (1 + Real.log (X : ℝ)) *
          ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2)) := by
    have hCbil_nn : 0 ≤ C_bil := by
      have h1_4 : ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ) := by
        have := Real.one_le_rpow hX_ge1 (by norm_num : (0 : ℝ) ≤ 586 / 1000)
        simp only [Nat.cast_one, one_mul]
        linarith
      have h0 := hbil X hX 1 1 1 0 0 (fun _ ↦ 0) (fun _ ↦ 0) 1 1
        le_rfl le_rfl (by omega) le_rfl (Real.one_le_rpow hX_ge1 (by norm_num))
        (Real.one_le_rpow hX_ge1 (by norm_num)) h1_4
        (by norm_num) (by norm_num)
        (fun _ _ ↦ by rw [abs_zero]; positivity)
        (fun _ _ ↦ by rw [abs_zero]; positivity)
      have h1 : 0 ≤ C_bil * 1 * 1 * (X : ℝ) ^ (498 / 1000 : ℝ) := (abs_nonneg _).trans h0
      exact nonneg_of_mul_nonneg_left (by simpa using h1) (by positivity)
    have h1l : 0 ≤ 1 + Real.log (1 : ℝ) := by rw [Real.log_one]; norm_num
    have h1lX : 0 ≤ 1 + Real.log (X : ℝ) := by linarith [Real.log_nonneg hX_ge1]
    refine add_nonneg (by positivity) (add_nonneg (by positivity) ?_)
    exact mul_nonneg (mul_nonneg (mul_nonneg h1lX h1l) h1lX) (by positivity)
  calc
    ∑ T ∈ U, |∑ p ∈ S_p, w_p p * ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
        (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
          ((((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ) -
            (H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ)))|
      ≤ ∑ _T ∈ U,
          (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) +
            ((C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
              (1 + Real.log (X : ℝ)) * (1 + Real.log 1) * (1 + Real.log (X : ℝ)) *
                ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2))) :=
          Finset.sum_le_sum hT_bd
    _ = (U.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_box : ℝ) * _ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast hU_card.trans hCbox_DP) hRHS_nn

private lemma prime_to_vonMangoldt_shell_error
    {X H P_lo P_hi : ℕ} {D_lo D_P y : ℝ}
    (hPlo3 : 3 ≤ P_lo) (hPlo_hi : P_lo < P_hi) (hPhi_y : (P_hi : ℝ) ≤ y + 1)
    (hDlo1 : 1 ≤ D_lo) (hDP1 : 1 ≤ D_P) (hy_gt1 : 1 < y)
    (S_lo S_hi : Finset ℕ) (hSlo : S_lo ⊆ Finset.Icc 1 ⌊D_lo⌋₊)
    (hShi : S_hi ⊆ Finset.Icc 1 ⌊D_P⌋₊) :
    let A := Finset.Ioc X (X + H)
    let Δ : ℕ → ℝ := fun m ↦ ((A.filter (fun n ↦ m ∣ n)).card : ℝ) - (H : ℝ) / (m : ℝ)
    let F : ℕ → ℝ := fun k ↦ ∑ d_lo ∈ S_lo, ∑ d_hi ∈ S_hi,
      (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
        Δ (k * d_lo * d_hi)
    let w : ℕ → ℝ := fun k ↦ 1 - Real.log (k : ℝ) / Real.log y
    |(∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow, w p * F p) -
        ∑ k ∈ Finset.Ico P_lo P_hi, (w k / Real.log (k : ℝ)) *
          (ArithmeticFunction.vonMangoldt k * F k)| ≤
      ((Nat.sqrt P_hi + 1 : ℕ) : ℝ) * ((Nat.log 2 P_hi + 1 : ℕ) : ℝ) *
        ((⌊D_lo⌋₊ : ℝ) * (⌊D_P⌋₊ : ℝ)) := by
  intro A Δ F w
  have hprim_eq : (Finset.Ico P_lo P_hi).filter Nat.Prime = P_hi.primesBelow \ P_lo.primesBelow := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_sdiff, Nat.mem_primesBelow]
    by_cases hp : p.Prime <;> simp [hp] <;> omega
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Ico P_lo P_hi) Nat.Prime
    (fun k ↦ (w k / Real.log (k : ℝ)) * (ArithmeticFunction.vonMangoldt k * F k))
  have hprim_sum :
      (∑ k ∈ (Finset.Ico P_lo P_hi).filter Nat.Prime,
          (w k / Real.log (k : ℝ)) * (ArithmeticFunction.vonMangoldt k * F k)) =
        ∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow, w p * F p := by
    rw [hprim_eq]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_m := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
    have hp_ge : P_lo ≤ p := by
      by_contra hlt
      exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesBelow.mpr ⟨by omega, hp_m.2⟩)
    have hlog_pos : 0 < Real.log (p : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp_m.2]
    field_simp [hlog_pos.ne']
  rw [← hsplit, hprim_sum, sub_add_cancel_left, abs_neg]
  let Bad := (Finset.Ico P_lo P_hi).filter (fun k ↦ ¬ k.Prime ∧ IsPrimePow k)
  have hbad_eq :
      (∑ k ∈ (Finset.Ico P_lo P_hi).filter (fun k ↦ ¬ k.Prime),
          (w k / Real.log (k : ℝ)) * (ArithmeticFunction.vonMangoldt k * F k)) =
        ∑ k ∈ Bad, (w k / Real.log (k : ℝ)) * (ArithmeticFunction.vonMangoldt k * F k) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.Ico P_lo P_hi).filter (fun k ↦ ¬ k.Prime)) IsPrimePow]
    have h0 : (∑ k ∈ ((Finset.Ico P_lo P_hi).filter (fun k ↦ ¬ k.Prime)).filter (fun k ↦ ¬ IsPrimePow k),
        (w k / Real.log (k : ℝ)) * (ArithmeticFunction.vonMangoldt k * F k)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hnpp : ¬ IsPrimePow k := (Finset.mem_filter.mp hk).2
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnpp, zero_mul, mul_zero]
    rw [h0, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Bad, Finset.mem_filter]; tauto
  rw [hbad_eq]
  have hinj : Bad.card ≤ (Finset.range (Nat.sqrt P_hi + 1) ×ˢ Finset.range (Nat.log 2 P_hi + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun k ↦ (k.minFac, k.factorization k.minFac)) ?_ ?_
    · intro k hk
      have hk_f := Finset.mem_filter.mp hk
      have hk_i := Finset.mem_Ico.mp hk_f.1
      rcases hk_f.2 with ⟨hnp, p, e, hp_prime, he_pos, hpe⟩
      have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp_prime
      have hk_ne : k ≠ 0 := by omega
      have hmin : k.minFac = p := by
        have hmp : k.minFac.Prime := Nat.minFac_prime (by omega)
        have hdvd : k.minFac ∣ p ^ e := by rw [hpe]; exact Nat.minFac_dvd k
        exact (Nat.prime_dvd_prime_iff_eq hmp hp_nat).mp (hmp.dvd_of_dvd_pow hdvd)
      have hfact : k.factorization k.minFac = e := by
        rw [hmin, ← hpe, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          hp_nat.factorization_self, mul_one]
      have he_ne1 : e ≠ 1 := by
        intro h1; rw [h1, pow_one] at hpe; exact hnp (hpe ▸ hp_nat)
      have he2 : 2 ≤ e := by omega
      have hp2_lt : p ^ 2 < P_hi := by
        calc
          p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp_nat.pos he2
          _ = k := hpe
          _ < P_hi := hk_i.2
      have hp_le_sq : p ≤ Nat.sqrt P_hi := Nat.le_sqrt.mpr (by rw [sq] at hp2_lt; omega)
      have h2e_lt : 2 ^ e < P_hi := by
        calc
          2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp_nat.two_le e
          _ = k := hpe
          _ < P_hi := hk_i.2
      have he_le_log : e ≤ Nat.log 2 P_hi := by
        by_contra hlt
        have h1 : Nat.log 2 P_hi + 1 ≤ e := by omega
        have h2 : P_hi < 2 ^ (Nat.log 2 P_hi + 1) := Nat.lt_pow_succ_log_self (by norm_num) P_hi
        have h3 : 2 ^ (Nat.log 2 P_hi + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) h1
        omega
      dsimp only
      rw [hmin] at hfact
      rw [hmin, hfact]
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have hpow_eq : ∀ k ∈ Bad, k.minFac ^ (k.factorization k.minFac) = k := by
        intro k hk
        rcases (Finset.mem_filter.mp hk).2 with ⟨_, p, e, hp_prime, _, hpe⟩
        have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp_prime
        have hmin : k.minFac = p := by
          have hmp : k.minFac.Prime := Nat.minFac_prime (by
            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1; omega)
          have hdvd : k.minFac ∣ p ^ e := by rw [hpe]; exact Nat.minFac_dvd k
          exact (Nat.prime_dvd_prime_iff_eq hmp hp_nat).mp (hmp.dvd_of_dvd_pow hdvd)
        have hfact : k.factorization k.minFac = e := by
          rw [hmin, ← hpe, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            hp_nat.factorization_self, mul_one]
        rw [hmin] at hfact
        rw [hmin, hfact, hpe]
      dsimp only at heq
      have hbase : k₁.minFac = k₂.minFac := (Prod.ext_iff.mp heq).1
      have hexp : k₁.factorization k₁.minFac = k₂.factorization k₂.minFac := (Prod.ext_iff.mp heq).2
      rw [← hpow_eq k₁ hk₁, ← hpow_eq k₂ hk₂, hexp, hbase]
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hinj
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy_gt1
  have hterm_bd : ∀ k ∈ Bad,
      |(w k / Real.log (k : ℝ)) * (ArithmeticFunction.vonMangoldt k * F k)| ≤
        ((⌊D_lo⌋₊ : ℝ) * (⌊D_P⌋₊ : ℝ)) := by
    intro k hk
    have hk_i := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
    have hk_ge3 : 3 ≤ k := by omega
    have hk_le_y : (k : ℝ) ≤ y := by
      have hk_fl : k ≤ ⌊y⌋₊ := by
        by_contra hlt
        have h1 : ⌊y⌋₊ + 1 ≤ k := by omega
        have h2 : (⌊y⌋₊ + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
        have h3 : (k : ℝ) + 1 ≤ (P_hi : ℝ) := by exact_mod_cast hk_i.2
        have h4 := Nat.lt_floor_add_one y
        linarith
      exact (by exact_mod_cast hk_fl : (k : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hlogk_le : Real.log (k : ℝ) ≤ Real.log y := Real.log_le_log (by positivity) hk_le_y
    have hw_nn : 0 ≤ w k := by
      dsimp [w]; linarith [(div_le_one hlogy_pos).mpr hlogk_le]
    have hw_le1 : w k ≤ 1 := by
      dsimp [w]; linarith [div_nonneg hlogk_pos.le hlogy_pos.le]
    have hcoeff : |(w k / Real.log (k : ℝ)) * ArithmeticFunction.vonMangoldt k| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (div_nonneg hw_nn hlogk_pos.le) ArithmeticFunction.vonMangoldt_nonneg)]
      calc
        (w k / Real.log (k : ℝ)) * ArithmeticFunction.vonMangoldt k
          ≤ (1 / Real.log (k : ℝ)) * Real.log (k : ℝ) :=
              mul_le_mul (div_le_div_of_nonneg_right hw_le1 hlogk_pos.le)
                ArithmeticFunction.vonMangoldt_le_log ArithmeticFunction.vonMangoldt_nonneg
                (by positivity)
        _ = 1 := by field_simp [hlogk_pos.ne']
    have hF_bd : |F k| ≤ (⌊D_lo⌋₊ : ℝ) * (⌊D_P⌋₊ : ℝ) := by
      dsimp [F]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ d_lo ∈ S_lo, |∑ d_hi ∈ S_hi, (ArithmeticFunction.moebius d_lo : ℝ) *
            (ArithmeticFunction.moebius d_hi : ℝ) * Δ (k * d_lo * d_hi)|
          ≤ ∑ d_lo ∈ S_lo, ∑ d_hi ∈ S_hi, (1 : ℝ) := by
              refine Finset.sum_le_sum fun d_lo hdlo ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun d_hi hdhi ↦ ?_)
              have hdlo1 : 1 ≤ d_lo := (Finset.mem_Icc.mp (hSlo hdlo)).1
              have hdhi1 : 1 ≤ d_hi := (Finset.mem_Icc.mp (hShi hdhi)).1
              have hμ1 : |(ArithmeticFunction.moebius d_lo : ℝ)| ≤ 1 := by
                rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d_lo)
              have hμ2 : |(ArithmeticFunction.moebius d_hi : ℝ)| ≤ 1 := by
                rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d_hi)
              have hΔ1 : |Δ (k * d_lo * d_hi)| ≤ 1 :=
                abs_disc_le_one X H (k * d_lo * d_hi) (Nat.mul_pos (Nat.mul_pos (by omega) hdlo1) hdhi1)
              rw [abs_mul, abs_mul]
              calc
                |(ArithmeticFunction.moebius d_lo : ℝ)| * |(ArithmeticFunction.moebius d_hi : ℝ)| *
                    |Δ (k * d_lo * d_hi)|
                  ≤ 1 * 1 * 1 := by gcongr
                _ = 1 := by ring
        _ = (S_lo.card : ℝ) * (S_hi.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (⌊D_lo⌋₊ : ℝ) * (⌊D_P⌋₊ : ℝ) := by
              have h1 : S_lo.card ≤ ⌊D_lo⌋₊ := by
                simpa using Finset.card_le_card hSlo
              have h2 : S_hi.card ≤ ⌊D_P⌋₊ := by
                simpa using Finset.card_le_card hShi
              exact mul_le_mul (by exact_mod_cast h1) (by exact_mod_cast h2)
                (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc
      |(w k / Real.log (k : ℝ)) * (ArithmeticFunction.vonMangoldt k * F k)|
        = |(w k / Real.log (k : ℝ)) * ArithmeticFunction.vonMangoldt k| * |F k| := by
            rw [← mul_assoc, abs_mul]
      _ ≤ 1 * ((⌊D_lo⌋₊ : ℝ) * (⌊D_P⌋₊ : ℝ)) :=
            mul_le_mul hcoeff hF_bd (abs_nonneg _) (by positivity)
      _ = _ := one_mul _
  calc
    |∑ k ∈ Bad, (w k / Real.log (k : ℝ)) * (ArithmeticFunction.vonMangoldt k * F k)|
      ≤ ∑ k ∈ Bad, |(w k / Real.log (k : ℝ)) * (ArithmeticFunction.vonMangoldt k * F k)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Bad, ((⌊D_lo⌋₊ : ℝ) * (⌊D_P⌋₊ : ℝ)) := Finset.sum_le_sum hterm_bd
    _ = (Bad.card : ℝ) * ((⌊D_lo⌋₊ : ℝ) * (⌊D_P⌋₊ : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.sqrt P_hi + 1 : ℕ) : ℝ) * ((Nat.log 2 P_hi + 1 : ℕ) : ℝ) *
          ((⌊D_lo⌋₊ : ℝ) * (⌊D_P⌋₊ : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hinj

private lemma list_map_sum_eq_range (g : ℕ → ℝ) :
    ∀ (L : List ℕ) (K : ℕ), L.length ≤ K →
      (L.map g).sum = ∑ j ∈ Finset.range K, if hj : j < L.length then g (L[j]'hj) else 0
  | [], _, _ => by simp
  | x :: xs, K, hK => by
    simp only [List.length_cons] at hK
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have hxs : xs.length ≤ K' := by omega
    rw [List.map_cons, List.sum_cons, list_map_sum_eq_range g xs K' hxs,
      Finset.sum_range_succ', add_comm (g x)]
    have h0 : (if hj : 0 < (x :: xs).length then g ((x :: xs)[0]'hj) else 0) = g x := by
      simp
    have htail :
        (∑ k ∈ Finset.range K', if hk : k < xs.length then g (xs[k]'hk) else 0) =
          ∑ k ∈ Finset.range K', if hk : k + 1 < (x :: xs).length then g ((x :: xs)[k + 1]'hk) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k < xs.length
      · have hk1 : k + 1 < (x :: xs).length := by simp; omega
        rw [dif_pos hk1, dif_pos hk]; rfl
      · have hk1 : ¬ k + 1 < (x :: xs).length := by simp; omega
        rw [dif_neg hk1, dif_neg hk]
    rw [h0, htail]

private lemma list_sort_sum_eq_range {F_n : Finset ℕ} {K : ℕ} (hK : F_n.card ≤ K)
    (g : ℕ → ℝ) :
    (∑ a ∈ F_n, g a) =
      ∑ j ∈ Finset.range K, if hj : j < (F_n.sort (· ≤ ·)).length then
        g ((F_n.sort (· ≤ ·))[j]'hj) else 0 := by
  set L := F_n.sort (· ≤ ·)
  have hnodup : L.Nodup := F_n.sort_nodup (· ≤ ·)
  have htoFin : L.toFinset = F_n := F_n.sort_toFinset (· ≤ ·)
  have hlen : L.length ≤ K := by simpa [L, Finset.length_sort] using hK
  have h1 : (∑ a ∈ F_n, g a) = (L.map g).sum := by
    rw [← htoFin, List.sum_toFinset _ hnodup]
  exact h1.trans (list_map_sum_eq_range g L K hlen)

private lemma vaughan_high_typeI_block_bound
    {X₀_tI : ℕ} {C_tI : ℝ}
    (htI : ∀ (X : ℕ), X₀_tI ≤ X →
      ∀ (S_n : Finset ℕ) (B₁ B₂ : ℕ → ℕ) (c : ℕ → ℝ) (C_c : ℝ) (useLog : Bool),
        0 ≤ C_c →
        (∀ n ∈ S_n, 1 ≤ n ∧ (n : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ) ∧
          |c n| ≤ C_c * (X : ℝ) ^ (1 / 1000 : ℝ) ∧
          (X : ℝ) ^ (372 / 1000 : ℝ) ≤ (B₁ n : ℝ) ∧ B₁ n ≤ B₂ n ∧ B₂ n ≤ 2 * B₁ n ∧
          (B₂ n : ℝ) ≤ (X : ℝ) ^ (430 / 1000 : ℝ) ∧
          (n : ℝ) * (B₁ n : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
        let w : ℕ → ℝ := fun b ↦ if useLog then Real.log (b : ℝ) else 1
        |∑ n ∈ S_n, c n *
            ∑ b ∈ Finset.Ico (B₁ n) (B₂ n),
              w b *
                ((((Finset.Ioc X (X + H)).filter (fun k ↦ n * b ∣ k)).card : ℝ) -
                  (H : ℝ) / ((n * b : ℕ) : ℝ))| ≤
          C_tI * C_c * (X : ℝ) ^ (498 / 1000 : ℝ))
    {C_div2 : ℝ} (hCdiv2 : 0 ≤ C_div2)
    (hdiv2 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div2 * (k : ℝ) ^ (1 / 2000 : ℝ))
    {X P₀ P₁ A_bound : ℕ} {D_lo D_P : ℝ}
    (hX : X₀_tI ≤ X) (hX10 : 10 ≤ X)
    (hP0 : 1 ≤ P₀) (hP01 : P₀ < P₁) (hP1_2 : P₁ ≤ 2 * P₀)
    (hP1_hi : (P₁ : ℝ) + 1 ≤ (X : ℝ) ^ (430 / 1000 : ℝ))
    (hDlo1 : 1 ≤ D_lo) (hDP1 : 1 ≤ D_P)
    (hDP_Dhi : (P₁ : ℝ) * D_P ≤ (X : ℝ) ^ (585 / 1000 : ℝ))
    (hDlo_Dhi_X : 2 * D_lo * (X : ℝ) ^ (585 / 1000 : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ))
    (hNmax_X : (X : ℝ) ^ (2135 / 10000 : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ))
    (hAbound : 1 ≤ A_bound)
    (S_lo S_hi : Finset ℕ)
    (hSlo : S_lo ⊆ Finset.Icc 1 ⌊D_lo⌋₊) (hShi : S_hi ⊆ Finset.Icc 1 ⌊D_P⌋₊)
    (c_a : ℕ → ℝ) (C_a_log : ℝ) (hCa : 0 ≤ C_a_log)
    (hca_bd : ∀ a ∈ Finset.Icc 1 A_bound, |c_a a| ≤ C_a_log * (X : ℝ) ^ (1 / 2000 : ℝ))
    (useLog : Bool) :
    let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
    let A : Finset ℕ := Finset.Ioc X (X + H)
    let Δ : ℕ → ℝ := fun m ↦ ((A.filter (fun n ↦ m ∣ n)).card : ℝ) - (H : ℝ) / (m : ℝ)
    let F : ℕ → ℝ := fun k ↦ ∑ d_lo ∈ S_lo, ∑ d_hi ∈ S_hi,
      (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
        Δ (k * d_lo * d_hi)
    let B_cut : ℕ := ⌊(X : ℝ) ^ (372 / 1000 : ℝ)⌋₊
    let w : ℕ → ℝ := fun b ↦ if useLog then Real.log (b : ℝ) else 1
    |∑ a ∈ Finset.Icc 1 A_bound, c_a a *
        ∑ b ∈ Finset.Ioc (max B_cut (P₀ / a)) (P₁ / a), w b * F (a * b)| ≤
      (C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ)) * C_tI * (C_a_log * C_div2) *
        (X : ℝ) ^ (498 / 1000 : ℝ) := by
  intro H A Δ F B_cut w
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  set N_max : ℕ := ⌊(X : ℝ) ^ (215 / 1000 : ℝ)⌋₊
  set K_div : ℕ := ⌊C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ)⌋₊
  have hNmax_le_X : N_max ≤ X := Nat.floor_le_of_le (by
    calc (X : ℝ) ^ (215 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _)
  have hBcut_gt : (X : ℝ) ^ (372 / 1000 : ℝ) < (B_cut : ℝ) + 1 := by
    have := Nat.lt_floor_add_one ((X : ℝ) ^ (372 / 1000 : ℝ))
    simpa [B_cut] using this
  let S_a := (Finset.Icc 1 A_bound).filter (fun a ↦ max B_cut (P₀ / a) < P₁ / a)
  let Triples := S_a ×ˢ (S_lo ×ˢ S_hi)
  have hmaps : ∀ t ∈ Triples, t.1 * t.2.1 * t.2.2 ∈ Finset.Icc 1 N_max := by
    intro t ht
    have ht1 := Finset.mem_product.mp ht
    have ht2 := Finset.mem_product.mp ht1.2
    have ha_f := Finset.mem_filter.mp ht1.1
    have ha1 : 1 ≤ t.1 := (Finset.mem_Icc.mp ha_f.1).1
    have hd1 : 1 ≤ t.2.1 := (Finset.mem_Icc.mp (hSlo ht2.1)).1
    have hd2 : 1 ≤ t.2.2 := (Finset.mem_Icc.mp (hShi ht2.2)).1
    have hB_lt : B_cut + 1 ≤ P₁ / t.1 := by have := ha_f.2; omega
    have ha_B_le : t.1 * (B_cut + 1) ≤ P₁ :=
      (Nat.mul_le_mul_left t.1 hB_lt).trans (Nat.mul_div_le P₁ t.1)
    have ha_B_r : (t.1 : ℝ) * ((B_cut : ℝ) + 1) ≤ (P₁ : ℝ) := by exact_mod_cast ha_B_le
    have hd1_r : (t.2.1 : ℝ) ≤ D_lo :=
      (by exact_mod_cast (Finset.mem_Icc.mp (hSlo ht2.1)).2 : (t.2.1 : ℝ) ≤ (⌊D_lo⌋₊ : ℝ)).trans
        (Nat.floor_le (by linarith))
    have hd2_r : (t.2.2 : ℝ) ≤ D_P :=
      (by exact_mod_cast (Finset.mem_Icc.mp (hShi ht2.2)).2 : (t.2.2 : ℝ) ≤ (⌊D_P⌋₊ : ℝ)).trans
        (Nat.floor_le (by linarith))
    have hprod_le : (t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ) := by
      have hBcut_pos : (0 : ℝ) < (B_cut : ℝ) + 1 := by positivity
      have h1 : (t.1 : ℝ) ≤ (P₁ : ℝ) / ((B_cut : ℝ) + 1) := (le_div_iff₀ hBcut_pos).mpr ha_B_r
      have h2 : (t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) ≤
          ((P₁ : ℝ) * D_P) * D_lo / ((B_cut : ℝ) + 1) := by
        calc
          (t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)
            ≤ ((P₁ : ℝ) / ((B_cut : ℝ) + 1)) * D_lo * D_P := by gcongr
          _ = ((P₁ : ℝ) * D_P) * D_lo / ((B_cut : ℝ) + 1) := by ring
      have h3 : ((P₁ : ℝ) * D_P) * D_lo ≤ (X : ℝ) ^ (586 / 1000 : ℝ) / 2 := by
        calc
          ((P₁ : ℝ) * D_P) * D_lo
            ≤ (X : ℝ) ^ (585 / 1000 : ℝ) * D_lo := mul_le_mul_of_nonneg_right hDP_Dhi (by linarith)
          _ = (2 * D_lo * (X : ℝ) ^ (585 / 1000 : ℝ)) / 2 := by ring
          _ ≤ (X : ℝ) ^ (586 / 1000 : ℝ) / 2 := div_le_div_of_nonneg_right hDlo_Dhi_X (by norm_num)
      have h4 : ((X : ℝ) ^ (586 / 1000 : ℝ) / 2) / ((B_cut : ℝ) + 1) ≤
          ((X : ℝ) ^ (586 / 1000 : ℝ) / 2) / (X : ℝ) ^ (372 / 1000 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hBcut_gt.le
      have h5 : ((X : ℝ) ^ (586 / 1000 : ℝ) / 2) / (X : ℝ) ^ (372 / 1000 : ℝ) =
          (1 / 2 : ℝ) * (X : ℝ) ^ (214 / 1000 : ℝ) := by
        rw [div_div, mul_comm 2, ← div_div, ← Real.rpow_sub hX_pos]
        norm_num; ring
      have h6 : (1 / 2 : ℝ) * (X : ℝ) ^ (214 / 1000 : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ) := by
        calc
          (1 / 2 : ℝ) * (X : ℝ) ^ (214 / 1000 : ℝ)
            ≤ 1 * (X : ℝ) ^ (214 / 1000 : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (X : ℝ) ^ (214 / 1000 : ℝ) := one_mul _
          _ ≤ (X : ℝ) ^ (215 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      exact h2.trans ((div_le_div_of_nonneg_right h3 hBcut_pos.le).trans (h4.trans (h5.trans_le h6)))
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos ha1 hd1) hd2,
      Nat.le_floor (by push_cast; exact hprod_le)⟩
  have hrewrite1 :
      (∑ a ∈ Finset.Icc 1 A_bound, c_a a *
          ∑ b ∈ Finset.Ioc (max B_cut (P₀ / a)) (P₁ / a), w b * F (a * b)) =
        ∑ t ∈ Triples, (c_a t.1 * (ArithmeticFunction.moebius t.2.1 : ℝ) *
            (ArithmeticFunction.moebius t.2.2 : ℝ)) *
          ∑ b ∈ Finset.Ico (max B_cut (P₀ / t.1) + 1) (P₁ / t.1 + 1),
            w b * Δ ((t.1 * t.2.1 * t.2.2) * b) := by
    have hIoc_eq : ∀ u v : ℕ, Finset.Ioc u v = Finset.Ico (u + 1) (v + 1) := fun u v ↦ by
      ext b; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    have hfilter_a :
        (∑ a ∈ Finset.Icc 1 A_bound, c_a a *
            ∑ b ∈ Finset.Ioc (max B_cut (P₀ / a)) (P₁ / a), w b * F (a * b)) =
          ∑ a ∈ S_a, c_a a *
            ∑ b ∈ Finset.Ico (max B_cut (P₀ / a) + 1) (P₁ / a + 1), w b * F (a * b) := by
      dsimp [S_a]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 A_bound) (fun a ↦ max B_cut (P₀ / a) < P₁ / a)]
      have h0 : (∑ a ∈ (Finset.Icc 1 A_bound).filter (fun a ↦ ¬ max B_cut (P₀ / a) < P₁ / a),
          c_a a * ∑ b ∈ Finset.Ioc (max B_cut (P₀ / a)) (P₁ / a), w b * F (a * b)) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hle : P₁ / a ≤ max B_cut (P₀ / a) := Nat.le_of_not_lt (Finset.mem_filter.mp ha).2
        rw [Finset.Ioc_eq_empty (not_lt.mpr hle), Finset.sum_empty, mul_zero]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hIoc_eq]
    rw [hfilter_a]
    have hinner : ∀ a : ℕ,
        (c_a a * ∑ b ∈ Finset.Ico (max B_cut (P₀ / a) + 1) (P₁ / a + 1), w b * F (a * b)) =
          ∑ d_lo ∈ S_lo, ∑ d_hi ∈ S_hi,
            (c_a a * (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ)) *
              ∑ b ∈ Finset.Ico (max B_cut (P₀ / a) + 1) (P₁ / a + 1),
                w b * Δ ((a * d_lo * d_hi) * b) := by
      intro a
      have hexp : ∀ b : ℕ, w b * F (a * b) = ∑ d_lo ∈ S_lo, ∑ d_hi ∈ S_hi,
          (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
            (w b * Δ ((a * d_lo * d_hi) * b)) := fun b ↦ by
        dsimp [F]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d_lo _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d_hi _ ↦ ?_
        rw [show a * b * d_lo * d_hi = (a * d_lo * d_hi) * b by ring]; ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hswap2 :
          (∑ d_lo ∈ S_lo, ∑ b ∈ Finset.Ico (max B_cut (P₀ / a) + 1) (P₁ / a + 1),
              ∑ d_hi ∈ S_hi, (ArithmeticFunction.moebius d_lo : ℝ) *
                (ArithmeticFunction.moebius d_hi : ℝ) * (w b * Δ ((a * d_lo * d_hi) * b))) =
            ∑ d_lo ∈ S_lo, ∑ d_hi ∈ S_hi,
              ∑ b ∈ Finset.Ico (max B_cut (P₀ / a) + 1) (P₁ / a + 1),
                (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                  (w b * Δ ((a * d_lo * d_hi) * b)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d_lo _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d_hi _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hinner]
    dsimp [Triples]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_product]
  let divs_n : ℕ → List ℕ := fun n ↦
    ((n.divisors).filter (fun a ↦ 1 ≤ a ∧ a ≤ A_bound ∧ max B_cut (P₀ / a) < P₁ / a)).sort (· ≤ ·)
  have hfib_eq :
      (∑ t ∈ Triples, (c_a t.1 * (ArithmeticFunction.moebius t.2.1 : ℝ) *
            (ArithmeticFunction.moebius t.2.2 : ℝ)) *
          ∑ b ∈ Finset.Ico (max B_cut (P₀ / t.1) + 1) (P₁ / t.1 + 1),
            w b * Δ ((t.1 * t.2.1 * t.2.2) * b)) =
        ∑ j ∈ Finset.range K_div,
          ∑ n ∈ (Finset.Icc 1 N_max).filter (fun n ↦ j < (divs_n n).length),
            (let a := (divs_n n).getD j 1
             c_a a * ∑ d_lo ∈ S_lo.filter (fun d_lo ↦ d_lo ∣ n / a ∧ (n / a) / d_lo ∈ S_hi),
               (ArithmeticFunction.moebius d_lo : ℝ) *
                 (ArithmeticFunction.moebius ((n / a) / d_lo) : ℝ)) *
              ∑ b ∈ Finset.Ico (max B_cut (P₀ / ((divs_n n).getD j 1)) + 1)
                  (P₁ / ((divs_n n).getD j 1) + 1),
                w b * Δ (n * b) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hn_eq : ∀ n ∈ Finset.Icc 1 N_max,
        (∑ t ∈ Triples.filter (fun t ↦ t.1 * t.2.1 * t.2.2 = n),
            (c_a t.1 * (ArithmeticFunction.moebius t.2.1 : ℝ) *
                (ArithmeticFunction.moebius t.2.2 : ℝ)) *
              ∑ b ∈ Finset.Ico (max B_cut (P₀ / t.1) + 1) (P₁ / t.1 + 1),
                w b * Δ ((t.1 * t.2.1 * t.2.2) * b)) =
          ∑ j ∈ Finset.range K_div,
            if j < (divs_n n).length then
              (let a := (divs_n n).getD j 1
               c_a a * ∑ d_lo ∈ S_lo.filter (fun d_lo ↦ d_lo ∣ n / a ∧ (n / a) / d_lo ∈ S_hi),
                 (ArithmeticFunction.moebius d_lo : ℝ) *
                   (ArithmeticFunction.moebius ((n / a) / d_lo) : ℝ)) *
                ∑ b ∈ Finset.Ico (max B_cut (P₀ / ((divs_n n).getD j 1)) + 1)
                    (P₁ / ((divs_n n).getD j 1) + 1),
                  w b * Δ (n * b)
            else 0 := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_le_X : n ≤ X := (Finset.mem_Icc.mp hn).2.trans hNmax_le_X
      set F_n := (n.divisors).filter (fun a ↦ 1 ≤ a ∧ a ≤ A_bound ∧ max B_cut (P₀ / a) < P₁ / a)
      have hcard_Fn : F_n.card ≤ K_div := by
        have h1 : F_n.card ≤ n.divisors.card := Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : (n.divisors.card : ℝ) ≤ C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ) := by
          refine (hdiv2 n hn1).trans (mul_le_mul_of_nonneg_left ?_ hCdiv2)
          exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn_le_X) (by norm_num)
        exact h1.trans (Nat.le_floor h2)
      have hmaps_a : ∀ t ∈ Triples.filter (fun t ↦ t.1 * t.2.1 * t.2.2 = n), t.1 ∈ F_n := by
        intro t ht
        have htf := Finset.mem_filter.mp ht
        have htm := Finset.mem_product.mp htf.1
        have hta := Finset.mem_filter.mp htm.1
        have ha_i := Finset.mem_Icc.mp hta.1
        have hdvd : t.1 ∣ n := ⟨t.2.1 * t.2.2, by rw [← htf.2]; ring⟩
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, ha_i.1, ha_i.2, hta.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_a]
      have hper_a : ∀ a ∈ F_n,
          (∑ t ∈ (Triples.filter (fun t ↦ t.1 * t.2.1 * t.2.2 = n)).filter (fun t ↦ t.1 = a),
              (c_a t.1 * (ArithmeticFunction.moebius t.2.1 : ℝ) *
                  (ArithmeticFunction.moebius t.2.2 : ℝ)) *
                ∑ b ∈ Finset.Ico (max B_cut (P₀ / t.1) + 1) (P₁ / t.1 + 1),
                  w b * Δ ((t.1 * t.2.1 * t.2.2) * b)) =
            (c_a a * ∑ d_lo ∈ S_lo.filter (fun d_lo ↦ d_lo ∣ n / a ∧ (n / a) / d_lo ∈ S_hi),
                (ArithmeticFunction.moebius d_lo : ℝ) *
                  (ArithmeticFunction.moebius ((n / a) / d_lo) : ℝ)) *
              ∑ b ∈ Finset.Ico (max B_cut (P₀ / a) + 1) (P₁ / a + 1), w b * Δ (n * b) := by
        intro a ha
        have ha_f := Finset.mem_filter.mp ha
        have ha1 : 1 ≤ a := ha_f.2.1
        have ha_dvd : a ∣ n := (Nat.mem_divisors.mp ha_f.1).1
        have hbij :
            (∑ t ∈ (Triples.filter (fun t ↦ t.1 * t.2.1 * t.2.2 = n)).filter (fun t ↦ t.1 = a),
                (c_a t.1 * (ArithmeticFunction.moebius t.2.1 : ℝ) *
                    (ArithmeticFunction.moebius t.2.2 : ℝ)) *
                  ∑ b ∈ Finset.Ico (max B_cut (P₀ / t.1) + 1) (P₁ / t.1 + 1),
                    w b * Δ ((t.1 * t.2.1 * t.2.2) * b)) =
              ∑ d_lo ∈ S_lo.filter (fun d_lo ↦ d_lo ∣ n / a ∧ (n / a) / d_lo ∈ S_hi),
                (c_a a * (ArithmeticFunction.moebius d_lo : ℝ) *
                    (ArithmeticFunction.moebius ((n / a) / d_lo) : ℝ)) *
                  ∑ b ∈ Finset.Ico (max B_cut (P₀ / a) + 1) (P₁ / a + 1), w b * Δ (n * b) := by
          refine Finset.sum_bij (fun t _ ↦ t.2.1) ?_ ?_ ?_ ?_
          · intro t ht
            have htf := Finset.mem_filter.mp ht
            have htm := Finset.mem_filter.mp htf.1
            have htp := Finset.mem_product.mp htm.1
            have htp2 := Finset.mem_product.mp htp.2
            have hd1 : 1 ≤ t.2.1 := (Finset.mem_Icc.mp (hSlo htp2.1)).1
            have hmul : a * (t.2.1 * t.2.2) = n := by rw [← htf.2, ← htm.2]; ring
            have hq : t.2.1 * t.2.2 = n / a := by
              have := congr_arg (· / a) hmul
              simpa [Nat.mul_div_cancel_left _ ha1] using this
            have hdvd : t.2.1 ∣ n / a := ⟨t.2.2, hq.symm⟩
            have hq2 : (n / a) / t.2.1 = t.2.2 := by
              rw [← hq, Nat.mul_div_cancel_left _ hd1]
            exact Finset.mem_filter.mpr ⟨htp2.1, hdvd, hq2.symm ▸ htp2.2⟩
          · intro t₁ ht₁ t₂ ht₂ heq
            have hf1 := Finset.mem_filter.mp ht₁
            have hf2 := Finset.mem_filter.mp ht₂
            have hm1 := Finset.mem_filter.mp hf1.1
            have hm2 := Finset.mem_filter.mp hf2.1
            have hp1 := Finset.mem_product.mp hm1.1
            have hp12 := Finset.mem_product.mp hp1.2
            have hd1 : 0 < t₁.2.1 := (Finset.mem_Icc.mp (hSlo hp12.1)).1
            have heq1 : t₁.1 = t₂.1 := hf1.2.trans hf2.2.symm
            have hmul1 : (t₁.1 * t₁.2.1) * t₁.2.2 = (t₁.1 * t₁.2.1) * t₂.2.2 := by
              rw [hm1.2, ← hm2.2, ← heq1, ← heq]
            have heq2 : t₁.2.2 = t₂.2.2 :=
              Nat.mul_left_cancel (Nat.mul_pos (by omega) hd1) hmul1
            exact Prod.ext heq1 (Prod.ext heq heq2)
          · intro d_lo hdlo
            have hdlof := Finset.mem_filter.mp hdlo
            have hta : a ∈ S_a := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨ha1, ha_f.2.2.1⟩, ha_f.2.2.2⟩
            refine ⟨(a, d_lo, (n / a) / d_lo), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hta, Finset.mem_product.mpr ⟨hdlof.1, hdlof.2.2⟩⟩, ?_⟩, rfl⟩, rfl⟩
            calc
              a * d_lo * ((n / a) / d_lo) = a * (d_lo * ((n / a) / d_lo)) := by ring
              _ = a * (n / a) := by rw [Nat.mul_div_cancel' hdlof.2.1]
              _ = n := Nat.mul_div_cancel' ha_dvd
          · intro t ht
            have htf := Finset.mem_filter.mp ht
            have hm := Finset.mem_filter.mp htf.1
            have hp2 := Finset.mem_product.mp (Finset.mem_product.mp hm.1).2
            have hd1 : 1 ≤ t.2.1 := (Finset.mem_Icc.mp (hSlo hp2.1)).1
            have hmul : a * (t.2.1 * t.2.2) = n := by rw [← htf.2, ← hm.2]; ring
            have hq : t.2.1 * t.2.2 = n / a := by
              have := congr_arg (· / a) hmul
              simpa [Nat.mul_div_cancel_left _ ha1] using this
            have hq2 : (n / a) / t.2.1 = t.2.2 := by rw [← hq, Nat.mul_div_cancel_left _ hd1]
            have hq2' : t.2.2 = (n / t.1) / t.2.1 := by rw [htf.2, hq2]
            rw [← htf.2, hm.2]
            congr 1
            rw [← hq2']
        rw [hbij, ← Finset.sum_mul]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d_lo _ ↦ by ring
      rw [Finset.sum_congr rfl hper_a]
      rw [list_sort_sum_eq_range hcard_Fn]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j < (divs_n n).length
      · rw [dif_pos hj, if_pos hj]
        have hget : (divs_n n).getD j 1 = (divs_n n)[j]'hj := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        rw [hget]
      · rw [dif_neg hj, if_neg hj]
    rw [Finset.sum_congr rfl hn_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_filter]
  rw [hrewrite1, hfib_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hj_bd : ∀ j ∈ Finset.range K_div,
      |∑ n ∈ (Finset.Icc 1 N_max).filter (fun n ↦ j < (divs_n n).length),
          (let a := (divs_n n).getD j 1
           c_a a * ∑ d_lo ∈ S_lo.filter (fun d_lo ↦ d_lo ∣ n / a ∧ (n / a) / d_lo ∈ S_hi),
             (ArithmeticFunction.moebius d_lo : ℝ) *
               (ArithmeticFunction.moebius ((n / a) / d_lo) : ℝ)) *
            ∑ b ∈ Finset.Ico (max B_cut (P₀ / ((divs_n n).getD j 1)) + 1)
                (P₁ / ((divs_n n).getD j 1) + 1),
              w b * Δ (n * b)| ≤
        C_tI * (C_a_log * C_div2) * (X : ℝ) ^ (498 / 1000 : ℝ) := by
    intro j _
    let S_n_j := (Finset.Icc 1 N_max).filter (fun n ↦
      j < (divs_n n).length ∧
      ∃ d_lo ∈ S_lo, d_lo ∣ n / ((divs_n n).getD j 1) ∧
        (n / ((divs_n n).getD j 1)) / d_lo ∈ S_hi)
    have hSnj_eq :
        (∑ n ∈ (Finset.Icc 1 N_max).filter (fun n ↦ j < (divs_n n).length),
            (let a := (divs_n n).getD j 1
             c_a a * ∑ d_lo ∈ S_lo.filter (fun d_lo ↦ d_lo ∣ n / a ∧ (n / a) / d_lo ∈ S_hi),
               (ArithmeticFunction.moebius d_lo : ℝ) *
                 (ArithmeticFunction.moebius ((n / a) / d_lo) : ℝ)) *
              ∑ b ∈ Finset.Ico (max B_cut (P₀ / ((divs_n n).getD j 1)) + 1)
                  (P₁ / ((divs_n n).getD j 1) + 1),
                w b * Δ (n * b)) =
          ∑ n ∈ S_n_j,
            (let a := (divs_n n).getD j 1
             c_a a * ∑ d_lo ∈ S_lo.filter (fun d_lo ↦ d_lo ∣ n / a ∧ (n / a) / d_lo ∈ S_hi),
               (ArithmeticFunction.moebius d_lo : ℝ) *
                 (ArithmeticFunction.moebius ((n / a) / d_lo) : ℝ)) *
              ∑ b ∈ Finset.Ico (max B_cut (P₀ / ((divs_n n).getD j 1)) + 1)
                  (P₁ / ((divs_n n).getD j 1) + 1),
                w b * Δ (n * b) := by
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 N_max).filter (fun n ↦ j < (divs_n n).length))
        (fun n ↦ ∃ d_lo ∈ S_lo, d_lo ∣ n / ((divs_n n).getD j 1) ∧
          (n / ((divs_n n).getD j 1)) / d_lo ∈ S_hi)]
      have h0 :
          (∑ n ∈ ((Finset.Icc 1 N_max).filter (fun n ↦ j < (divs_n n).length)).filter
              (fun n ↦ ¬ ∃ d_lo ∈ S_lo, d_lo ∣ n / ((divs_n n).getD j 1) ∧
                (n / ((divs_n n).getD j 1)) / d_lo ∈ S_hi),
              (let a := (divs_n n).getD j 1
               c_a a * ∑ d_lo ∈ S_lo.filter (fun d_lo ↦ d_lo ∣ n / a ∧ (n / a) / d_lo ∈ S_hi),
                 (ArithmeticFunction.moebius d_lo : ℝ) *
                   (ArithmeticFunction.moebius ((n / a) / d_lo) : ℝ)) *
                ∑ b ∈ Finset.Ico (max B_cut (P₀ / ((divs_n n).getD j 1)) + 1)
                    (P₁ / ((divs_n n).getD j 1) + 1),
                  w b * Δ (n * b)) = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hnot := (Finset.mem_filter.mp hn).2
        have hemp : S_lo.filter (fun d_lo ↦
            d_lo ∣ n / ((divs_n n).getD j 1) ∧ (n / ((divs_n n).getD j 1)) / d_lo ∈ S_hi) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro d_lo hdlo hcond
          exact hnot ⟨d_lo, hdlo, hcond⟩
        dsimp only; rw [hemp, Finset.sum_empty, mul_zero, zero_mul]
      rw [h0, add_zero]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext n; simp only [S_n_j, Finset.mem_filter]; tauto
    rw [hSnj_eq]
    let B₁_fn : ℕ → ℕ := fun n ↦ max B_cut (P₀ / ((divs_n n).getD j 1)) + 1
    let B₂_fn : ℕ → ℕ := fun n ↦ P₁ / ((divs_n n).getD j 1) + 1
    let c_eff : ℕ → ℝ := fun n ↦
      let a := (divs_n n).getD j 1
      c_a a * ∑ d_lo ∈ S_lo.filter (fun d_lo ↦ d_lo ∣ n / a ∧ (n / a) / d_lo ∈ S_hi),
        (ArithmeticFunction.moebius d_lo : ℝ) *
          (ArithmeticFunction.moebius ((n / a) / d_lo) : ℝ)
    refine (htI X hX S_n_j B₁_fn B₂_fn c_eff (C_a_log * C_div2) useLog (by positivity) ?_).trans_eq rfl
    intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hn_i := Finset.mem_Icc.mp hnf.1
    have hn1 : 1 ≤ n := hn_i.1
    have hn_le_N : n ≤ N_max := hn_i.2
    have hn_le_rpow : (n : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ) :=
      (by exact_mod_cast hn_le_N : (n : ℝ) ≤ (N_max : ℝ)).trans (Nat.floor_le (by positivity))
    have hn_le_X : n ≤ X := hn_le_N.trans hNmax_le_X
    rcases hnf.2 with ⟨hj, d_lo, hdlo, hdlo_dvd, hdhi_mem⟩
    set a := (divs_n n).getD j 1
    have ha_get : a = (divs_n n)[j]'hj := by
      dsimp [a]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    have ha_mem : a ∈ (n.divisors).filter
        (fun a ↦ 1 ≤ a ∧ a ≤ A_bound ∧ max B_cut (P₀ / a) < P₁ / a) := by
      rw [ha_get, ← Finset.mem_sort (r := (· ≤ ·))]
      exact List.getElem_mem hj
    have ha_f := Finset.mem_filter.mp ha_mem
    have ha_dvd : a ∣ n := (Nat.mem_divisors.mp ha_f.1).1
    rcases ha_f.2 with ⟨ha1, ha_Ab, ha_B⟩
    have hc_bd : |c_eff n| ≤ (C_a_log * C_div2) * (X : ℝ) ^ (1 / 1000 : ℝ) := by
      have hdiv_cnt :
          (S_lo.filter (fun d_lo ↦ d_lo ∣ n / a ∧ (n / a) / d_lo ∈ S_hi)).card ≤ n.divisors.card := by
        refine Finset.card_le_card_of_injOn id (fun d hd ↦ ?_) (fun _ _ _ _ h ↦ h)
        have hdf := Finset.mem_filter.mp hd
        exact Nat.mem_divisors.mpr ⟨hdf.2.1.trans (Nat.div_dvd_of_dvd ha_dvd), by omega⟩
      have hsum_bd :
          |∑ d_lo ∈ S_lo.filter (fun d_lo ↦ d_lo ∣ n / a ∧ (n / a) / d_lo ∈ S_hi),
              (ArithmeticFunction.moebius d_lo : ℝ) *
                (ArithmeticFunction.moebius ((n / a) / d_lo) : ℝ)| ≤
            C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ d_lo ∈ S_lo.filter _,
              |(ArithmeticFunction.moebius d_lo : ℝ) *
                (ArithmeticFunction.moebius ((n / a) / d_lo) : ℝ)|
            ≤ ∑ _d_lo ∈ S_lo.filter (fun d_lo ↦ d_lo ∣ n / a ∧ (n / a) / d_lo ∈ S_hi), (1 : ℝ) := by
                refine Finset.sum_le_sum fun d _ ↦ ?_
                have hμ1 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
                  rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
                have hμ2 : |(ArithmeticFunction.moebius ((n / a) / d) : ℝ)| ≤ 1 := by
                  rw [← Int.cast_abs]
                  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := (n / a) / d)
                rw [abs_mul]; exact (mul_le_mul hμ1 hμ2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          _ = ((S_lo.filter (fun d_lo ↦ d_lo ∣ n / a ∧ (n / a) / d_lo ∈ S_hi)).card : ℝ) := by
                simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n.divisors.card : ℝ) := by exact_mod_cast hdiv_cnt
          _ ≤ C_div2 * (n : ℝ) ^ (1 / 2000 : ℝ) := hdiv2 n hn1
          _ ≤ C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn_le_X) (by norm_num)) hCdiv2
      have hca := hca_bd a (Finset.mem_Icc.mpr ⟨ha1, ha_Ab⟩)
      dsimp [c_eff]
      rw [abs_mul]
      calc
        |c_a a| * |∑ d_lo ∈ _, _|
          ≤ (C_a_log * (X : ℝ) ^ (1 / 2000 : ℝ)) * (C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ)) :=
              mul_le_mul hca hsum_bd (abs_nonneg _) (by positivity)
        _ = (C_a_log * C_div2) * ((X : ℝ) ^ (1 / 2000 : ℝ) * (X : ℝ) ^ (1 / 2000 : ℝ)) := by ring
        _ = (C_a_log * C_div2) * (X : ℝ) ^ (1 / 1000 : ℝ) := by
              rw [← Real.rpow_add hX_pos]; congr 2; norm_num
    have hB1_lo : (X : ℝ) ^ (372 / 1000 : ℝ) ≤ (B₁_fn n : ℝ) := by
      change (X : ℝ) ^ (372 / 1000 : ℝ) ≤ ((max B_cut (P₀ / a) + 1 : ℕ) : ℝ)
      have hle : B_cut + 1 ≤ max B_cut (P₀ / a) + 1 := by omega
      exact hBcut_gt.le.trans (by exact_mod_cast hle)
    have hB12 : B₁_fn n ≤ B₂_fn n := by
      change max B_cut (P₀ / a) + 1 ≤ P₁ / a + 1; omega
    have hB2_2B1 : B₂_fn n ≤ 2 * B₁_fn n := by
      have hPdiv : P₁ / a ≤ 2 * (P₀ / a) + 1 := by
        have hlt : P₁ < (2 * (P₀ / a) + 2) * a := by
          have h1 : P₀ < (P₀ / a + 1) * a := by
            linarith [Nat.lt_div_mul_add (a := P₀) (by omega : 0 < a)]
          have h2 : (2 * (P₀ / a) + 2) * a = 2 * ((P₀ / a + 1) * a) := by ring
          omega
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega : 0 < a)).mpr hlt)
      change P₁ / a + 1 ≤ 2 * (max B_cut (P₀ / a) + 1)
      omega
    have hB2_hi : (B₂_fn n : ℝ) ≤ (X : ℝ) ^ (430 / 1000 : ℝ) := by
      have hdiv_le : P₁ / a ≤ P₁ := Nat.div_le_self P₁ a
      have hle : (B₂_fn n : ℝ) ≤ (P₁ : ℝ) + 1 := by
        change ((P₁ / a + 1 : ℕ) : ℝ) ≤ (P₁ : ℝ) + 1
        exact_mod_cast (by omega : P₁ / a + 1 ≤ P₁ + 1)
      exact hle.trans hP1_hi
    have hnB1_hi : (n : ℝ) * (B₁_fn n : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ) := by
      have haB1 : a * B₁_fn n ≤ 2 * P₁ := by
        change a * (max B_cut (P₀ / a) + 1) ≤ 2 * P₁
        by_cases hmax : P₀ / a ≤ B_cut
        · rw [max_eq_left hmax]
          have h1 : B_cut + 1 ≤ P₁ / a := by rw [max_eq_left hmax] at ha_B; exact ha_B
          have h2 : a * (B_cut + 1) ≤ a * (P₁ / a) := Nat.mul_le_mul_left a h1
          exact (h2.trans (Nat.mul_div_le P₁ a)).trans (by omega)
        · have hmax' : B_cut < P₀ / a := Nat.lt_of_not_le hmax
          rw [max_eq_right hmax'.le]
          have ha_B_lt : B_cut + 1 ≤ P₁ / a := by omega
          have ha_le_P1 : a ≤ P₁ :=
            (Nat.le_mul_of_pos_right a (by omega : 0 < B_cut + 1)).trans
              ((Nat.mul_le_mul_left a ha_B_lt).trans (Nat.mul_div_le P₁ a))
          have hmul : a * (P₀ / a + 1) = a * (P₀ / a) + a := by ring
          have hle1 : a * (P₀ / a) ≤ P₀ := Nat.mul_div_le P₀ a
          omega
      have hn_eq : n = a * (d_lo * ((n / a) / d_lo)) := by
        have h1 : d_lo * ((n / a) / d_lo) = n / a := Nat.mul_div_cancel' hdlo_dvd
        rw [h1, Nat.mul_div_cancel' ha_dvd]
      have hdlo_r : (d_lo : ℝ) ≤ D_lo :=
        (by exact_mod_cast (Finset.mem_Icc.mp (hSlo hdlo)).2 : (d_lo : ℝ) ≤ (⌊D_lo⌋₊ : ℝ)).trans
          (Nat.floor_le (by linarith))
      have hdhi_r : (((n / a) / d_lo : ℕ) : ℝ) ≤ D_P :=
        (by exact_mod_cast (Finset.mem_Icc.mp (hShi hdhi_mem)).2 :
            (((n / a) / d_lo : ℕ) : ℝ) ≤ (⌊D_P⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
      calc
        (n : ℝ) * (B₁_fn n : ℝ)
          = ((a * B₁_fn n : ℕ) : ℝ) * ((d_lo : ℝ) * (((n / a) / d_lo : ℕ) : ℝ)) := by
              conv_lhs => arg 1; arg 1; rw [hn_eq]
              push_cast; ring
        _ ≤ (2 * (P₁ : ℝ)) * (D_lo * D_P) := by
              gcongr; exact_mod_cast haB1
        _ = 2 * D_lo * ((P₁ : ℝ) * D_P) := by ring
        _ ≤ 2 * D_lo * (X : ℝ) ^ (585 / 1000 : ℝ) := by gcongr
        _ ≤ (X : ℝ) ^ (586 / 1000 : ℝ) := hDlo_Dhi_X
    exact ⟨hn1, hn_le_rpow, hc_bd, hB1_lo, hB12, hB2_2B1, hB2_hi, hnB1_hi⟩
  calc
    ∑ j ∈ Finset.range K_div, _
      ≤ ∑ _j ∈ Finset.range K_div, C_tI * (C_a_log * C_div2) * (X : ℝ) ^ (498 / 1000 : ℝ) :=
          Finset.sum_le_sum hj_bd
    _ = (K_div : ℝ) * (C_tI * (C_a_log * C_div2) * (X : ℝ) ^ (498 / 1000 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ)) * C_tI * (C_a_log * C_div2) *
          (X : ℝ) ^ (498 / 1000 : ℝ) := by
          have hK_le : (K_div : ℝ) ≤ C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ) := Nat.floor_le (by positivity)
          have hC_nn : 0 ≤ C_tI * (C_a_log * C_div2) * (X : ℝ) ^ (498 / 1000 : ℝ) := by
            have h0 := htI X hX ∅ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) 1 false (by norm_num) (by simp)
            have h1 : 0 ≤ C_tI * 1 * (X : ℝ) ^ (498 / 1000 : ℝ) := (abs_nonneg _).trans h0
            have hCtI_nn : 0 ≤ C_tI := nonneg_of_mul_nonneg_left (by simpa using h1) (by positivity)
            positivity
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right hK_le hC_nn

private lemma cross_vaughan_tuple_bound
    {X₀_cr : ℕ} {C_cr : ℝ}
    (hcross : ∀ (X : ℕ), X₀_cr ≤ X →
      ∀ (P P' A₁ A₂ B₁ B₂ D₁ D₂ : ℕ) (f_a f_b g₁ g₂ : ℕ → ℝ) (C_w : ℝ),
        1 ≤ P → P < P' → P' ≤ 2 * P →
        1 ≤ A₁ → A₁ ≤ A₂ → A₂ ≤ 2 * A₁ →
        1 ≤ B₁ → B₁ ≤ B₂ → B₂ ≤ 2 * B₁ →
        1 ≤ D₁ → 1 ≤ D₂ →
        (P : ℝ) / 4 ≤ (A₁ : ℝ) * (B₁ : ℝ) →
        (A₂ : ℝ) * (B₂ : ℝ) ≤ 4 * (P' : ℝ) →
        (B₂ : ℝ) * (2 * (D₁ : ℝ)) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) →
        (A₂ : ℝ) * (2 * (D₂ : ℝ)) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) →
        (A₁ : ℝ) * (B₁ : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ) →
        0 ≤ C_w →
        (∀ a ∈ Finset.Ico A₁ A₂, |f_a a| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ b ∈ Finset.Ico B₁ B₂, |f_b b| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ d₁ ∈ Finset.Ico D₁ (2 * D₁), |g₁ d₁| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ d₂ ∈ Finset.Ico D₂ (2 * D₂), |g₂ d₂| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
        |∑ a ∈ Finset.Ico A₁ A₂,
            ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P < a * b ∧ a * b ≤ P'),
              ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
                f_a a * f_b b * g₁ d₁ * g₂ d₂ *
                  ((((Finset.Ioc X (X + H)).filter (fun k ↦ a * b * d₁ * d₂ ∣ k)).card : ℝ) -
                    (H : ℝ) / ((a * b * d₁ * d₂ : ℕ) : ℝ))| ≤
          C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ))
    {X z₀ z P₀ P₁ A₁ A₂ B₁ B₂ D_lo_nat : ℕ} {D_P M₀ R₀ C_w W_ab N_div : ℝ}
    (hX : X₀_cr ≤ X) (hX1 : 1 ≤ X)
    (hz₀ : 2 ≤ z₀) (hz : z₀ ≤ z)
    (hP0 : 1 ≤ P₀) (hP01 : P₀ < P₁) (hP1_2 : P₁ ≤ 2 * P₀)
    (hA1 : 1 ≤ A₁) (hA12 : A₁ ≤ A₂) (hA2_2A1 : A₂ ≤ 2 * A₁)
    (hB1 : 1 ≤ B₁) (hB12 : B₁ ≤ B₂) (hB2_2B1 : B₂ ≤ 2 * B₁)
    (hDP1 : 1 ≤ D_P) (hM₀1 : 1 ≤ M₀) (hR₀1 : 1 ≤ R₀) (_hMR : M₀ * R₀ = D_P)
    (hDlo1 : 1 ≤ D_lo_nat)
    (hAB_lo : (P₀ : ℝ) / 4 ≤ (A₁ : ℝ) * (B₁ : ℝ))
    (hAB_hi : (A₂ : ℝ) * (B₂ : ℝ) ≤ 4 * (P₁ : ℝ))
    (hBD1 : (B₂ : ℝ) * (2 * ((D_lo_nat : ℝ) * M₀)) ≤ (X : ℝ) ^ (375 / 1000 : ℝ))
    (hAD2 : (A₂ : ℝ) * (2 * R₀) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hABDR : (A₁ : ℝ) * (B₁ : ℝ) * ((D_lo_nat : ℝ) * M₀) * R₀ ≤ (X : ℝ) ^ (586 / 1000 : ℝ))
    (hCw1 : 1 ≤ C_w) (hWab : 0 ≤ W_ab) (hNdiv_nn : 0 ≤ N_div)
    (hdiv_d1 : ∀ d₁ ∈ Finset.Icc 1 ⌊(D_lo_nat : ℝ) * M₀⌋₊,
      (d₁.divisors.card : ℝ) ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hdiv_n : ∀ n ∈ Finset.Ioc X (X + (⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1)),
      (n.divisors.card : ℝ) ≤ N_div)
    (f_a f_b : ℕ → ℝ)
    (hf_a : ∀ a ∈ Finset.Ico A₁ A₂, |f_a a| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hf_b : ∀ b ∈ Finset.Ico B₁ B₂, |f_b b| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hfab : ∀ a ∈ Finset.Ico A₁ A₂, ∀ b ∈ Finset.Ico B₁ B₂, |f_a a * f_b b| ≤ W_ab)
    (S_lo : Finset ℕ) (hSlo : ∀ d ∈ S_lo, 1 ≤ d ∧ d ≤ D_lo_nat)
    (idx : ℕ → ℕ) (T T_A T_B : List ℕ) (c : ℕ) (hc : 1 ≤ c)
    (hm_le : ∀ m ∈ boxTupleSet ⌊D_P⌋₊ idx T_A, (m : ℝ) ≤ M₀)
    (hr_le : ∀ r ∈ boxTupleSet ⌊D_P⌋₊ idx T_B, (r : ℝ) ≤ R₀)
    (hT_rough : ∀ d ∈ boxTupleSet ⌊D_P⌋₊ idx T, ∀ p ∈ d.primeFactors, z₀ ≤ p ∧ p < z)
    (hfac : ∀ f : ℕ → ℝ, (c : ℝ) * ∑ d ∈ boxTupleSet ⌊D_P⌋₊ idx T, f d =
      ∑ m ∈ boxTupleSet ⌊D_P⌋₊ idx T_A,
        ∑ r ∈ (boxTupleSet ⌊D_P⌋₊ idx T_B).filter (Nat.Coprime m ·), f (m * r)) :
    let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
    let M_max : ℕ := ⌊(D_lo_nat : ℝ) * M₀⌋₊
    let R_max : ℕ := ⌊R₀⌋₊
    |∑ a ∈ Finset.Ico A₁ A₂,
        ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
          f_a a * f_b b *
            ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                ((((Finset.Ioc X (X + H)).filter (fun k ↦ a * b * d_lo * d_hi ∣ k)).card : ℝ) -
                  (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ))| ≤
      ((Nat.log 2 M_max + 1 : ℕ) : ℝ) * ((Nat.log 2 R_max + 1 : ℕ) : ℝ) *
        C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
      (W_ab * N_div ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
        W_ab * (1 + Real.log (A₂ : ℝ)) * (1 + Real.log (B₂ : ℝ)) *
          (1 + Real.log (D_lo_nat : ℝ)) * ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (⌊D_P⌋₊ : ℝ)) ^ 2)) := by
  intro H M_max R_max
  set A := Finset.Ioc X (X + H)
  set Δ : ℕ → ℝ := fun k ↦ ((A.filter (fun n ↦ k ∣ n)).card : ℝ) - (H : ℝ) / (k : ℝ)
  set S_m := (boxTupleSet ⌊D_P⌋₊ idx T_A).filter (fun m ↦ ∀ p ∈ m.primeFactors, z₀ ≤ p ∧ p < z)
  set S_r := (boxTupleSet ⌊D_P⌋₊ idx T_B).filter (fun r ↦ ∀ p ∈ r.primeFactors, z₀ ≤ p ∧ p < z)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hMmax1 : 1 ≤ M_max := by
    refine Nat.le_floor ?_
    have h1 : (1 : ℝ) ≤ (D_lo_nat : ℝ) := by exact_mod_cast hDlo1
    calc
      (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (D_lo_nat : ℝ) * M₀ := mul_le_mul h1 hM₀1 zero_le_one (by positivity)
  have hRmax1 : 1 ≤ R_max := Nat.le_floor hR₀1
  have hDP_nat1 : 1 ≤ ⌊D_P⌋₊ := Nat.le_floor hDP1
  have hSm_prop : ∀ m ∈ S_m,
      1 ≤ m ∧ m ≤ ⌊D_P⌋₊ ∧ Squarefree m ∧ ∀ p ∈ m.primeFactors, z₀ ≤ p ∧ p < z := by
    intro m hm
    have h1 := Finset.mem_filter.mp hm
    have h2 := Finset.mem_filter.mp h1.1
    have h3 := Finset.mem_Icc.mp h2.1
    exact ⟨h3.1, h3.2, h2.2.1, h1.2⟩
  have hSr_prop : ∀ r ∈ S_r,
      1 ≤ r ∧ r ≤ ⌊D_P⌋₊ ∧ Squarefree r ∧ ∀ p ∈ r.primeFactors, z₀ ≤ p ∧ p < z := by
    intro r hr
    have h1 := Finset.mem_filter.mp hr
    have h2 := Finset.mem_filter.mp h1.1
    have h3 := Finset.mem_Icc.mp h2.1
    exact ⟨h3.1, h3.2, h2.2.1, h1.2⟩
  have hSm_sub : S_m ⊆ Finset.Icc 1 ⌊D_P⌋₊ := fun m hm ↦
    Finset.mem_Icc.mpr ⟨(hSm_prop m hm).1, (hSm_prop m hm).2.1⟩
  have hSr_sub : S_r ⊆ Finset.Icc 1 ⌊D_P⌋₊ := fun r hr ↦
    Finset.mem_Icc.mpr ⟨(hSr_prop r hr).1, (hSr_prop r hr).2.1⟩
  have hSr_R : ∀ r ∈ S_r, r ∈ Finset.Icc 1 R_max := fun r hr ↦
    Finset.mem_Icc.mpr ⟨(hSr_prop r hr).1, Nat.le_floor (hr_le r (Finset.mem_filter.mp hr).1)⟩
  have hSm_M : ∀ m ∈ S_m, (m : ℝ) ≤ M₀ := fun m hm ↦
    hm_le m (Finset.mem_filter.mp hm).1
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hc1_le : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hsplit :
      (c : ℝ) * (∑ a ∈ Finset.Ico A₁ A₂,
          ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
            f_a a * f_b b *
              ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
                (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                  Δ (a * b * d_lo * d_hi)) =
        (∑ a ∈ Finset.Ico A₁ A₂,
            ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
              ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r,
                f_a a * f_b b * (ArithmeticFunction.moebius d_lo : ℝ) *
                  (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                  Δ (a * b * d_lo * m * r)) -
          (∑ a ∈ Finset.Ico A₁ A₂,
            ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
              ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
                f_a a * f_b b * (ArithmeticFunction.moebius d_lo : ℝ) *
                  (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                  Δ (a * b * d_lo * m * r)) := by
    have hinner : ∀ a b d_lo : ℕ,
        (c : ℝ) * ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
              Δ (a * b * d_lo * d_hi) =
          (∑ m ∈ S_m, ∑ r ∈ S_r,
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
                (ArithmeticFunction.moebius r : ℝ) * Δ (a * b * d_lo * m * r)) -
            (∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
                (ArithmeticFunction.moebius r : ℝ) * Δ (a * b * d_lo * m * r)) := by
      intro a b d_lo
      rw [boxTupleSet_coprime_rough_eq hc hT_rough hfac]
      have hsub :
          (∑ m ∈ S_m, ∑ r ∈ S_r.filter (Nat.Coprime m ·),
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius (m * r) : ℝ) *
                Δ (a * b * d_lo * (m * r))) =
            ∑ m ∈ S_m, ∑ r ∈ S_r.filter (Nat.Coprime m ·),
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
                (ArithmeticFunction.moebius r : ℝ) * Δ (a * b * d_lo * m * r) := by
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
        have hcop : Nat.Coprime m r := (Finset.mem_filter.mp hr).2
        have hμ := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
        change _ * ((ArithmeticFunction.moebius (m * r) : ℤ) : ℝ) * _ = _
        rw [hμ, Int.cast_mul, show a * b * d_lo * (m * r) = a * b * d_lo * m * r by ring]
        ring
      rw [hsub]
      have hpart : ∀ m ∈ S_m,
          (∑ r ∈ S_r.filter (Nat.Coprime m ·),
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
                (ArithmeticFunction.moebius r : ℝ) * Δ (a * b * d_lo * m * r)) =
            (∑ r ∈ S_r, (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
                (ArithmeticFunction.moebius r : ℝ) * Δ (a * b * d_lo * m * r)) -
              (∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
                (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
                  (ArithmeticFunction.moebius r : ℝ) * Δ (a * b * d_lo * m * r)) := fun m _ ↦ by
        rw [← Finset.sum_filter_add_sum_filter_not S_r (Nat.Coprime m ·)]; ring
      rw [Finset.sum_congr rfl hpart, Finset.sum_sub_distrib]
    calc
      (c : ℝ) * (∑ a ∈ Finset.Ico A₁ A₂,
          ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
            f_a a * f_b b * ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                Δ (a * b * d_lo * d_hi))
        = ∑ a ∈ Finset.Ico A₁ A₂,
            ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
              ∑ d_lo ∈ S_lo, f_a a * f_b b *
                ((c : ℝ) * ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
                  (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                    Δ (a * b * d_lo * d_hi)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d_lo _ ↦ by ring
      _ = ∑ a ∈ Finset.Ico A₁ A₂,
            ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
              ∑ d_lo ∈ S_lo,
                ((∑ m ∈ S_m, ∑ r ∈ S_r,
                    f_a a * f_b b * (ArithmeticFunction.moebius d_lo : ℝ) *
                      (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                      Δ (a * b * d_lo * m * r)) -
                  (∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
                    f_a a * f_b b * (ArithmeticFunction.moebius d_lo : ℝ) *
                      (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                      Δ (a * b * d_lo * m * r))) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
              Finset.sum_congr rfl fun d_lo _ ↦ ?_
            rw [hinner, mul_sub]
            congr 1 <;>
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = _ := by simp_rw [Finset.sum_sub_distrib]
  -- Bound the main decoupled sum via `hcross`.
  let g₁ : ℕ → ℝ := fun d₁ ↦
    ∑ d_lo ∈ S_lo, ∑ m ∈ S_m,
      if d_lo * m = d₁ then (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) else 0
  let g₂ : ℕ → ℝ := fun d₂ ↦ if d₂ ∈ S_r then (ArithmeticFunction.moebius d₂ : ℝ) else 0
  have hprod_d1 : ∀ d_lo ∈ S_lo, ∀ m ∈ S_m, d_lo * m ∈ Finset.Icc 1 M_max := by
    intro d_lo hdlo m hm
    have h1 : 1 ≤ d_lo := (hSlo d_lo hdlo).1
    have h2 : 1 ≤ m := (Finset.mem_Icc.mp (hSm_sub hm)).1
    have hdlo_le : (d_lo : ℝ) ≤ (D_lo_nat : ℝ) := by exact_mod_cast (hSlo d_lo hdlo).2
    have hm_le' : (m : ℝ) ≤ M₀ := hSm_M m hm
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos h1 h2,
      Nat.le_floor (by push_cast; exact mul_le_mul hdlo_le hm_le' (Nat.cast_nonneg _) (Nat.cast_nonneg _))⟩
  have hmain_eq :
      (∑ a ∈ Finset.Ico A₁ A₂,
          ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
            ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r,
              f_a a * f_b b * (ArithmeticFunction.moebius d_lo : ℝ) *
                (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                Δ (a * b * d_lo * m * r)) =
        ∑ k₁ ∈ Finset.range (Nat.log 2 M_max + 1),
          ∑ k₂ ∈ Finset.range (Nat.log 2 R_max + 1),
            ∑ a ∈ Finset.Ico A₁ A₂,
              ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                ∑ d₁ ∈ Finset.Ico (2 ^ k₁) (min (2 * 2 ^ k₁) (M_max + 1)),
                  ∑ d₂ ∈ Finset.Ico (2 ^ k₂) (min (2 * 2 ^ k₂) (R_max + 1)),
                    f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂) := by
    have hswap : ∀ a b : ℕ,
        (∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r,
            f_a a * f_b b * (ArithmeticFunction.moebius d_lo : ℝ) *
              (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
              Δ (a * b * d_lo * m * r)) =
          ∑ d₁ ∈ Finset.Icc 1 M_max, ∑ d₂ ∈ Finset.Icc 1 R_max,
            f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂) := by
      intro a b
      have h_d1 :
          (∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r,
              f_a a * f_b b * (ArithmeticFunction.moebius d_lo : ℝ) *
                (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                Δ (a * b * d_lo * m * r)) =
            ∑ d₁ ∈ Finset.Icc 1 M_max, ∑ r ∈ S_r,
              f_a a * f_b b * g₁ d₁ * (ArithmeticFunction.moebius r : ℝ) * Δ (a * b * d₁ * r) := by
        have hstep :
            (∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r,
                f_a a * f_b b * (ArithmeticFunction.moebius d_lo : ℝ) *
                  (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                  Δ (a * b * d_lo * m * r)) =
              ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ d₁ ∈ Finset.Icc 1 M_max,
                if d_lo * m = d₁ then
                  ∑ r ∈ S_r, f_a a * f_b b * (ArithmeticFunction.moebius d_lo : ℝ) *
                    (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                    Δ (a * b * d₁ * r)
                else 0 := by
          refine Finset.sum_congr rfl fun d_lo hdlo ↦ Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.sum_ite_eq_of_mem _ _ _ (hprod_d1 d_lo hdlo m hm)]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [show a * b * d_lo * m * r = a * b * (d_lo * m) * r by ring]
        rw [hstep]
        have hcomm1 :
            (∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ d₁ ∈ Finset.Icc 1 M_max,
                if d_lo * m = d₁ then
                  ∑ r ∈ S_r, f_a a * f_b b * (ArithmeticFunction.moebius d_lo : ℝ) *
                    (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                    Δ (a * b * d₁ * r)
                else 0) =
              ∑ d₁ ∈ Finset.Icc 1 M_max, ∑ d_lo ∈ S_lo, ∑ m ∈ S_m,
                if d_lo * m = d₁ then
                  ∑ r ∈ S_r, f_a a * f_b b * (ArithmeticFunction.moebius d_lo : ℝ) *
                    (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                    Δ (a * b * d₁ * r)
                else 0 := by
          rw [show (∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ d₁ ∈ Finset.Icc 1 M_max,
                if d_lo * m = d₁ then
                  ∑ r ∈ S_r, f_a a * f_b b * (ArithmeticFunction.moebius d_lo : ℝ) *
                    (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                    Δ (a * b * d₁ * r)
                else 0) =
              ∑ d_lo ∈ S_lo, ∑ d₁ ∈ Finset.Icc 1 M_max, ∑ m ∈ S_m,
                if d_lo * m = d₁ then
                  ∑ r ∈ S_r, f_a a * f_b b * (ArithmeticFunction.moebius d_lo : ℝ) *
                    (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                    Δ (a * b * d₁ * r)
                else 0 from Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [hcomm1]
        refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
        have hswap_r :
            (∑ d_lo ∈ S_lo, ∑ m ∈ S_m,
                if d_lo * m = d₁ then
                  ∑ r ∈ S_r, f_a a * f_b b * (ArithmeticFunction.moebius d_lo : ℝ) *
                    (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                    Δ (a * b * d₁ * r)
                else 0) =
              ∑ r ∈ S_r, ∑ d_lo ∈ S_lo, ∑ m ∈ S_m,
                (if d_lo * m = d₁ then (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) else 0) *
                  (f_a a * f_b b * (ArithmeticFunction.moebius r : ℝ) * Δ (a * b * d₁ * r)) := by
          have h1 : ∀ d_lo m : ℕ,
              (if d_lo * m = d₁ then
                  ∑ r ∈ S_r, f_a a * f_b b * (ArithmeticFunction.moebius d_lo : ℝ) *
                    (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                    Δ (a * b * d₁ * r)
                else 0) =
                ∑ r ∈ S_r,
                  (if d_lo * m = d₁ then (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) else 0) *
                    (f_a a * f_b b * (ArithmeticFunction.moebius r : ℝ) * Δ (a * b * d₁ * r)) := fun d_lo m ↦ by
            by_cases heq : d_lo * m = d₁
            · rw [if_pos heq, if_pos heq]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
            · rw [if_neg heq, if_neg heq]; simp
          simp_rw [h1]
          rw [show (∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r,
                (if d_lo * m = d₁ then (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) else 0) *
                  (f_a a * f_b b * (ArithmeticFunction.moebius r : ℝ) * Δ (a * b * d₁ * r))) =
              ∑ d_lo ∈ S_lo, ∑ r ∈ S_r, ∑ m ∈ S_m,
                (if d_lo * m = d₁ then (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) else 0) *
                  (f_a a * f_b b * (ArithmeticFunction.moebius r : ℝ) * Δ (a * b * d₁ * r))
              from Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [hswap_r]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp_rw [← Finset.sum_mul]
        dsimp [g₁]; ring
      rw [h_d1]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 R_max) (fun d₂ ↦ d₂ ∈ S_r)]
      have hzero :
          (∑ d₂ ∈ (Finset.Icc 1 R_max).filter (fun d₂ ↦ d₂ ∉ S_r),
              f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂)) = 0 := by
        refine Finset.sum_eq_zero fun d₂ hd₂ ↦ ?_
        have hnot := (Finset.mem_filter.mp hd₂).2
        dsimp [g₂]; rw [if_neg hnot, mul_zero, zero_mul]
      rw [hzero, add_zero]
      have hfilt : (Finset.Icc 1 R_max).filter (fun d₂ ↦ d₂ ∈ S_r) = S_r := by
        ext d₂; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact hSr_R d₂
      rw [hfilt]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      dsimp [g₂]; rw [if_pos hr]
    simp_rw [hswap]
    have hfilt_ico : ∀ (N k : ℕ), (Finset.Icc 1 N).filter (fun m ↦ 2 ^ k ≤ m ∧ m < 2 * 2 ^ k) =
        Finset.Ico (2 ^ k) (min (2 * 2 ^ k) (N + 1)) := fun N k ↦ by
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
    have hblock_sum : ∀ a b : ℕ,
        (∑ d₁ ∈ Finset.Icc 1 M_max, ∑ d₂ ∈ Finset.Icc 1 R_max,
            f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂)) =
          ∑ k₁ ∈ Finset.range (Nat.log 2 M_max + 1),
            ∑ k₂ ∈ Finset.range (Nat.log 2 R_max + 1),
              ∑ d₁ ∈ Finset.Ico (2 ^ k₁) (min (2 * 2 ^ k₁) (M_max + 1)),
                ∑ d₂ ∈ Finset.Ico (2 ^ k₂) (min (2 * 2 ^ k₂) (R_max + 1)),
                  f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂) := by
      intro a b
      rw [sum_subset_Icc_eq_dyadic_blocks hMmax1 (Finset.Icc 1 M_max) Subset.rfl]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [hfilt_ico M_max k₁]
      have h1 : ∀ d₁ : ℕ,
          (∑ d₂ ∈ Finset.Icc 1 R_max, f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂)) =
            ∑ k₂ ∈ Finset.range (Nat.log 2 R_max + 1),
              ∑ d₂ ∈ Finset.Ico (2 ^ k₂) (min (2 * 2 ^ k₂) (R_max + 1)),
                f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂) := by
        intro d₁
        rw [sum_subset_Icc_eq_dyadic_blocks hRmax1 (Finset.Icc 1 R_max) Subset.rfl]
        refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
        rw [hfilt_ico R_max k₂]
      simp_rw [h1]
      rw [Finset.sum_comm]
    simp_rw [hblock_sum]
    rw [show (∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
          ∑ k₁ ∈ Finset.range (Nat.log 2 M_max + 1),
            ∑ k₂ ∈ Finset.range (Nat.log 2 R_max + 1),
              ∑ d₁ ∈ Finset.Ico (2 ^ k₁) (min (2 * 2 ^ k₁) (M_max + 1)),
                ∑ d₂ ∈ Finset.Ico (2 ^ k₂) (min (2 * 2 ^ k₂) (R_max + 1)),
                  f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂)) =
        ∑ a ∈ Finset.Ico A₁ A₂, ∑ k₁ ∈ Finset.range (Nat.log 2 M_max + 1),
          ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
            ∑ k₂ ∈ Finset.range (Nat.log 2 R_max + 1),
              ∑ d₁ ∈ Finset.Ico (2 ^ k₁) (min (2 * 2 ^ k₁) (M_max + 1)),
                ∑ d₂ ∈ Finset.Ico (2 ^ k₂) (min (2 * 2 ^ k₂) (R_max + 1)),
                  f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂)
        from Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    have hk2_swap :
        (∑ a ∈ Finset.Ico A₁ A₂,
            ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
              ∑ k₂ ∈ Finset.range (Nat.log 2 R_max + 1),
                ∑ d₁ ∈ Finset.Ico (2 ^ k₁) (min (2 * 2 ^ k₁) (M_max + 1)),
                  ∑ d₂ ∈ Finset.Ico (2 ^ k₂) (min (2 * 2 ^ k₂) (R_max + 1)),
                    f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂)) =
          ∑ a ∈ Finset.Ico A₁ A₂, ∑ k₂ ∈ Finset.range (Nat.log 2 R_max + 1),
            ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
              ∑ d₁ ∈ Finset.Ico (2 ^ k₁) (min (2 * 2 ^ k₁) (M_max + 1)),
                ∑ d₂ ∈ Finset.Ico (2 ^ k₂) (min (2 * 2 ^ k₂) (R_max + 1)),
                  f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hk2_swap, Finset.sum_comm]
  have hg₁_bd : ∀ d₁ : ℕ, |g₁ d₁| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ) := by
    intro d₁
    by_cases hd₁_mem : d₁ ∈ Finset.Icc 1 M_max
    · have hdiv_cnt :
          (S_lo.filter (fun d_lo ↦ ∃ m ∈ S_m, d_lo * m = d₁)).card ≤ d₁.divisors.card := by
        refine Finset.card_le_card_of_injOn id (fun d hd ↦ ?_) (fun _ _ _ _ h ↦ h)
        rcases Finset.mem_filter.mp hd with ⟨_, m, _, hm⟩
        exact Nat.mem_divisors.mpr ⟨⟨m, hm.symm⟩, by have := (Finset.mem_Icc.mp hd₁_mem).1; omega⟩
      have hrewrite_g1 :
          g₁ d₁ = ∑ d_lo ∈ S_lo.filter (fun d_lo ↦ ∃ m ∈ S_m, d_lo * m = d₁),
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius (d₁ / d_lo) : ℝ) := by
        dsimp [g₁]
        rw [← Finset.sum_filter_add_sum_filter_not S_lo (fun d_lo ↦ ∃ m ∈ S_m, d_lo * m = d₁)]
        have hz0 :
            (∑ d_lo ∈ S_lo.filter (fun d_lo ↦ ¬ ∃ m ∈ S_m, d_lo * m = d₁), ∑ m ∈ S_m,
                if d_lo * m = d₁ then (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius m : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun d_lo hdlo ↦ Finset.sum_eq_zero fun m hm ↦ ?_
          have hnot := (Finset.mem_filter.mp hdlo).2
          rw [if_neg (fun heq ↦ hnot ⟨m, hm, heq⟩)]
        rw [hz0, add_zero]
        refine Finset.sum_congr rfl fun d_lo hdlo ↦ ?_
        rcases Finset.mem_filter.mp hdlo with ⟨hdlo_mem, m₀, hm₀, hm₀_eq⟩
        have hdlo1 : 0 < d_lo := (hSlo d_lo hdlo_mem).1
        have hm₀_div : m₀ = d₁ / d_lo := by
          have := congr_arg (· / d_lo) hm₀_eq
          simpa [Nat.mul_div_cancel_left _ hdlo1] using this
        rw [Finset.sum_eq_single m₀]
        · rw [if_pos hm₀_eq, hm₀_div]
        · intro m _ hne; rw [if_neg (fun heq ↦ hne (Nat.mul_left_cancel hdlo1 (heq.trans hm₀_eq.symm)))]
        · intro hnot; exfalso; exact hnot hm₀
      rw [hrewrite_g1]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ d_lo ∈ S_lo.filter (fun d_lo ↦ ∃ m ∈ S_m, d_lo * m = d₁),
            |(ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius (d₁ / d_lo) : ℝ)|
          ≤ ∑ _d_lo ∈ S_lo.filter (fun d_lo ↦ ∃ m ∈ S_m, d_lo * m = d₁), (1 : ℝ) := by
              refine Finset.sum_le_sum fun d_lo _ ↦ ?_
              have hμ1 : |(ArithmeticFunction.moebius d_lo : ℝ)| ≤ 1 := by
                rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d_lo)
              have hμ2 : |(ArithmeticFunction.moebius (d₁ / d_lo) : ℝ)| ≤ 1 := by
                rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d₁ / d_lo)
              rw [abs_mul]; exact (mul_le_mul hμ1 hμ2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        _ = ((S_lo.filter (fun d_lo ↦ ∃ m ∈ S_m, d_lo * m = d₁)).card : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d₁.divisors.card : ℝ) := by exact_mod_cast hdiv_cnt
        _ ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ) := hdiv_d1 d₁ hd₁_mem
    · have hz1 : g₁ d₁ = 0 := by
        dsimp [g₁]
        refine Finset.sum_eq_zero fun d_lo hdlo ↦ Finset.sum_eq_zero fun m hm ↦ ?_
        rw [if_neg (fun heq ↦ hd₁_mem (by rw [← heq]; exact hprod_d1 d_lo hdlo m hm))]
      rw [hz1, abs_zero]
      exact mul_nonneg (zero_le_one.trans hCw1) (Real.rpow_nonneg hX_pos.le _)
  have hg₂_bd : ∀ d₂ : ℕ, |g₂ d₂| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ) := fun d₂ ↦ by
    have h1 : |g₂ d₂| ≤ 1 := by
      dsimp [g₂]
      split_ifs
      · rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d₂)
      · rw [abs_zero]; exact zero_le_one
    exact h1.trans (by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ) :=
            mul_le_mul hCw1 (Real.one_le_rpow hX_ge1 (by norm_num)) zero_le_one (zero_le_one.trans hCw1))
  have hmain_bd :
      |∑ a ∈ Finset.Ico A₁ A₂,
          ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
            ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r,
              f_a a * f_b b * (ArithmeticFunction.moebius d_lo : ℝ) *
                (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                Δ (a * b * d_lo * m * r)| ≤
        ((Nat.log 2 M_max + 1 : ℕ) : ℝ) * ((Nat.log 2 R_max + 1 : ℕ) : ℝ) *
          C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by
    rw [hmain_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hblock : ∀ k₁ ∈ Finset.range (Nat.log 2 M_max + 1),
        |∑ k₂ ∈ Finset.range (Nat.log 2 R_max + 1),
            ∑ a ∈ Finset.Ico A₁ A₂,
              ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                ∑ d₁ ∈ Finset.Ico (2 ^ k₁) (min (2 * 2 ^ k₁) (M_max + 1)),
                  ∑ d₂ ∈ Finset.Ico (2 ^ k₂) (min (2 * 2 ^ k₂) (R_max + 1)),
                    f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂)| ≤
          ((Nat.log 2 R_max + 1 : ℕ) : ℝ) * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by
      intro k₁ hk₁
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hk1_le : 2 ^ k₁ ≤ M_max := Nat.pow_le_of_le_log (by omega)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁))
      have hinner : ∀ k₂ ∈ Finset.range (Nat.log 2 R_max + 1),
          |∑ a ∈ Finset.Ico A₁ A₂,
              ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                ∑ d₁ ∈ Finset.Ico (2 ^ k₁) (min (2 * 2 ^ k₁) (M_max + 1)),
                  ∑ d₂ ∈ Finset.Ico (2 ^ k₂) (min (2 * 2 ^ k₂) (R_max + 1)),
                    f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂)| ≤
            C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by
        intro k₂ hk₂
        have hk2_le : 2 ^ k₂ ≤ R_max := Nat.pow_le_of_le_log (by omega)
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂))
        set D₁ := 2 ^ k₁
        set D₂ := 2 ^ k₂
        have hD1_pos : 1 ≤ D₁ := Nat.one_le_pow k₁ 2 (by norm_num)
        have hD2_pos : 1 ≤ D₂ := Nat.one_le_pow k₂ 2 (by norm_num)
        have hD1_le : (D₁ : ℝ) ≤ (D_lo_nat : ℝ) * M₀ :=
          (by exact_mod_cast hk1_le : (D₁ : ℝ) ≤ (M_max : ℝ)).trans (Nat.floor_le (by positivity))
        have hD2_le : (D₂ : ℝ) ≤ R₀ :=
          (by exact_mod_cast hk2_le : (D₂ : ℝ) ≤ (R_max : ℝ)).trans (Nat.floor_le (by positivity))
        have hBD1' : (B₂ : ℝ) * (2 * (D₁ : ℝ)) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD1_le (by norm_num))
            (Nat.cast_nonneg _)).trans hBD1
        have hAD2' : (A₂ : ℝ) * (2 * (D₂ : ℝ)) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD2_le (by norm_num))
            (Nat.cast_nonneg _)).trans hAD2
        have hABDR' : (A₁ : ℝ) * (B₁ : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ) := by
          have h1 : (A₁ : ℝ) * (B₁ : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) ≤
              (A₁ : ℝ) * (B₁ : ℝ) * ((D_lo_nat : ℝ) * M₀) * R₀ := by
            gcongr
          exact h1.trans hABDR
        let g₁' : ℕ → ℝ := fun d₁ ↦ if d₁ < M_max + 1 then g₁ d₁ else 0
        let g₂' : ℕ → ℝ := fun d₂ ↦ if d₂ < R_max + 1 then g₂ d₂ else 0
        have heq_sub :
            (∑ a ∈ Finset.Ico A₁ A₂,
                ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                  ∑ d₁ ∈ Finset.Ico D₁ (min (2 * D₁) (M_max + 1)),
                    ∑ d₂ ∈ Finset.Ico D₂ (min (2 * D₂) (R_max + 1)),
                      f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂)) =
              ∑ a ∈ Finset.Ico A₁ A₂,
                ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                  ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁),
                    ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
                      f_a a * f_b b * g₁' d₁ * g₂' d₂ * Δ (a * b * d₁ * d₂) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          have hI1 :
              (∑ d₁ ∈ Finset.Ico D₁ (min (2 * D₁) (M_max + 1)),
                  ∑ d₂ ∈ Finset.Ico D₂ (min (2 * D₂) (R_max + 1)),
                    f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂)) =
                ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁),
                  ∑ d₂ ∈ Finset.Ico D₂ (min (2 * D₂) (R_max + 1)),
                    f_a a * f_b b * g₁' d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂) := by
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico D₁ (2 * D₁)) (· < M_max + 1)]
            have hz :
                (∑ d₁ ∈ (Finset.Ico D₁ (2 * D₁)).filter (fun d₁ ↦ ¬ d₁ < M_max + 1),
                    ∑ d₂ ∈ Finset.Ico D₂ (min (2 * D₂) (R_max + 1)),
                      f_a a * f_b b * g₁' d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂)) = 0 :=
              Finset.sum_eq_zero fun d₁ hd₁ ↦ Finset.sum_eq_zero fun d₂ _ ↦ by
                dsimp [g₁']; rw [if_neg (Finset.mem_filter.mp hd₁).2, mul_zero, zero_mul, zero_mul]
            rw [hz, add_zero]
            have hfilt1 : (Finset.Ico D₁ (2 * D₁)).filter (· < M_max + 1) =
                Finset.Ico D₁ (min (2 * D₁) (M_max + 1)) := by
              ext d₁; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
            rw [hfilt1]
            refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
            have hd1_lt : d₁ < M_max + 1 := (lt_min_iff.mp (Finset.mem_Ico.mp hd₁).2).2
            dsimp [g₁']; rw [if_pos hd1_lt]
          rw [hI1]
          refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico D₂ (2 * D₂)) (· < R_max + 1)]
          have hz :
              (∑ d₂ ∈ (Finset.Ico D₂ (2 * D₂)).filter (fun d₂ ↦ ¬ d₂ < R_max + 1),
                  f_a a * f_b b * g₁' d₁ * g₂' d₂ * Δ (a * b * d₁ * d₂)) = 0 :=
            Finset.sum_eq_zero fun d₂ hd₂ ↦ by
              dsimp [g₂']; rw [if_neg (Finset.mem_filter.mp hd₂).2, mul_zero, zero_mul]
          rw [hz, add_zero]
          have hfilt2 : (Finset.Ico D₂ (2 * D₂)).filter (· < R_max + 1) =
              Finset.Ico D₂ (min (2 * D₂) (R_max + 1)) := by
            ext d₂; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
          rw [hfilt2]
          refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
          have hd2_lt : d₂ < R_max + 1 := (lt_min_iff.mp (Finset.mem_Ico.mp hd₂).2).2
          dsimp [g₂']; rw [if_pos hd2_lt]
        rw [heq_sub]
        exact hcross X hX P₀ P₁ A₁ A₂ B₁ B₂ D₁ D₂ f_a f_b g₁' g₂' C_w
          hP0 hP01 hP1_2 hA1 hA12 hA2_2A1 hB1 hB12 hB2_2B1 hD1_pos hD2_pos
          hAB_lo hAB_hi hBD1' hAD2' hABDR' (zero_le_one.trans hCw1) hf_a hf_b
          (fun d₁ _ ↦ by
            dsimp [g₁']; split_ifs
            · exact hg₁_bd d₁
            · rw [abs_zero]; exact mul_nonneg (zero_le_one.trans hCw1) (Real.rpow_nonneg hX_pos.le _))
          (fun d₂ _ ↦ by
            dsimp [g₂']; split_ifs
            · exact hg₂_bd d₂
            · rw [abs_zero]; exact mul_nonneg (zero_le_one.trans hCw1) (Real.rpow_nonneg hX_pos.le _))
      calc
        ∑ k₂ ∈ Finset.range (Nat.log 2 R_max + 1), _
          ≤ ∑ _k₂ ∈ Finset.range (Nat.log 2 R_max + 1), C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) :=
              Finset.sum_le_sum hinner
        _ = ((Nat.log 2 R_max + 1 : ℕ) : ℝ) * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    calc
      ∑ k₁ ∈ Finset.range (Nat.log 2 M_max + 1), _
        ≤ ∑ _k₁ ∈ Finset.range (Nat.log 2 M_max + 1),
            ((Nat.log 2 R_max + 1 : ℕ) : ℝ) * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) :=
            Finset.sum_le_sum hblock
      _ = ((Nat.log 2 M_max + 1 : ℕ) : ℝ) * ((Nat.log 2 R_max + 1 : ℕ) : ℝ) *
            C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  -- Bound the non-coprime correction term via `noncoprime_five_factor_error_bound`.
  let S_ab : Finset (ℕ × ℕ) :=
    ((Finset.Ico A₁ A₂) ×ˢ (Finset.Ico B₁ B₂)).filter (fun q ↦ P₀ < q.1 * q.2 ∧ q.1 * q.2 ≤ P₁)
  have hnc_eq :
      (∑ a ∈ Finset.Ico A₁ A₂,
          ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
            ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
              f_a a * f_b b * (ArithmeticFunction.moebius d_lo : ℝ) *
                (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                Δ (a * b * d_lo * m * r)) =
        ∑ q ∈ S_ab, ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
          (f_a q.1 * f_b q.2) * (ArithmeticFunction.moebius d_lo : ℝ) *
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
            Δ (q.1 * q.2 * d_lo * m * r) := by
    dsimp [S_ab]
    have hstep : ∀ a : ℕ,
        (∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
            ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
              f_a a * f_b b * (ArithmeticFunction.moebius d_lo : ℝ) *
                (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                Δ (a * b * d_lo * m * r)) =
          ∑ b ∈ Finset.Ico B₁ B₂,
            if P₀ < a * b ∧ a * b ≤ P₁ then
              ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
                (f_a a * f_b b) * (ArithmeticFunction.moebius d_lo : ℝ) *
                  (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                  Δ (a * b * d_lo * m * r)
            else 0 := fun a ↦ by
      rw [Finset.sum_filter]
    simp_rw [hstep]
    rw [← Finset.sum_product']
    exact (Finset.sum_filter _ _).symm
  have hnc_bd :
      |∑ a ∈ Finset.Ico A₁ A₂,
          ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
            ∑ d_lo ∈ S_lo, ∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
              f_a a * f_b b * (ArithmeticFunction.moebius d_lo : ℝ) *
                (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                Δ (a * b * d_lo * m * r)| ≤
        W_ab * N_div ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
          W_ab * (1 + Real.log (A₂ : ℝ)) * (1 + Real.log (B₂ : ℝ)) *
            (1 + Real.log (D_lo_nat : ℝ)) * ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (⌊D_P⌋₊ : ℝ)) ^ 2) := by
    rw [hnc_eq]
    have hH1 : 1 ≤ H := by dsimp [H]; omega
    have hA2_1 : 1 ≤ A₂ := hA1.trans hA12
    have hB2_1 : 1 ≤ B₂ := hB1.trans hB12
    have hSab : ∀ q ∈ S_ab, q.1 ∈ Finset.Icc 1 A₂ ∧ q.2 ∈ Finset.Icc 1 B₂ := by
      intro q hq
      have hp := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
      have ha := Finset.mem_Ico.mp hp.1
      have hb := Finset.mem_Ico.mp hp.2
      exact ⟨Finset.mem_Icc.mpr ⟨hA1.trans ha.1, ha.2.le⟩,
        Finset.mem_Icc.mpr ⟨hB1.trans hb.1, hb.2.le⟩⟩
    have hwab : ∀ q ∈ S_ab, |f_a q.1 * f_b q.2| ≤ W_ab := by
      intro q hq
      have hp := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
      exact hfab q.1 hp.1 q.2 hp.2
    exact noncoprime_five_factor_error_bound hH1 hz₀ hz hDlo1 hDP_nat1 hA2_1 hB2_1 hWab hNdiv_nn
      hdiv_n S_ab (fun a b ↦ f_a a * f_b b) hSab hwab S_lo hSlo S_m S_r hSm_prop hSr_prop
  have hRHS_nn : 0 ≤
      ((Nat.log 2 M_max + 1 : ℕ) : ℝ) * ((Nat.log 2 R_max + 1 : ℕ) : ℝ) *
        C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
      (W_ab * N_div ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
        W_ab * (1 + Real.log (A₂ : ℝ)) * (1 + Real.log (B₂ : ℝ)) *
          (1 + Real.log (D_lo_nat : ℝ)) * ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (⌊D_P⌋₊ : ℝ)) ^ 2)) :=
    le_trans (abs_nonneg _) (le_trans (abs_add_le _ _) (add_le_add hmain_bd hnc_bd))
  have hmul_c :
      (c : ℝ) * |∑ a ∈ Finset.Ico A₁ A₂,
          ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
            f_a a * f_b b *
              ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
                (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                  Δ (a * b * d_lo * d_hi)| ≤
        ((Nat.log 2 M_max + 1 : ℕ) : ℝ) * ((Nat.log 2 R_max + 1 : ℕ) : ℝ) *
          C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
        (W_ab * N_div ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
          W_ab * (1 + Real.log (A₂ : ℝ)) * (1 + Real.log (B₂ : ℝ)) *
            (1 + Real.log (D_lo_nat : ℝ)) * ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (⌊D_P⌋₊ : ℝ)) ^ 2)) := by
    calc
      (c : ℝ) * |∑ a ∈ Finset.Ico A₁ A₂, _|
        = |(c : ℝ) * ∑ a ∈ Finset.Ico A₁ A₂, _| := by
            rw [abs_mul, abs_of_pos hc_pos]
      _ = |((∑ a ∈ Finset.Ico A₁ A₂, _) - (∑ a ∈ Finset.Ico A₁ A₂, _))| := by
            rw [hsplit]
      _ ≤ |∑ a ∈ Finset.Ico A₁ A₂, _| + |∑ a ∈ Finset.Ico A₁ A₂, _| := abs_sub _ _
      _ ≤ _ := add_le_add hmain_bd hnc_bd
  calc
    |∑ a ∈ Finset.Ico A₁ A₂, _|
      = 1 * |∑ a ∈ Finset.Ico A₁ A₂, _| := (one_mul _).symm
    _ ≤ (c : ℝ) * |∑ a ∈ Finset.Ico A₁ A₂, _| :=
          mul_le_mul_of_nonneg_right hc1_le (abs_nonneg _)
    _ ≤ _ := hmul_c

private lemma cross_vaughan_block_bound
    {X₀_cr : ℕ} {C_cr : ℝ}
    (hcross : ∀ (X : ℕ), X₀_cr ≤ X →
      ∀ (P P' A₁ A₂ B₁ B₂ D₁ D₂ : ℕ) (f_a f_b g₁ g₂ : ℕ → ℝ) (C_w : ℝ),
        1 ≤ P → P < P' → P' ≤ 2 * P →
        1 ≤ A₁ → A₁ ≤ A₂ → A₂ ≤ 2 * A₁ →
        1 ≤ B₁ → B₁ ≤ B₂ → B₂ ≤ 2 * B₁ →
        1 ≤ D₁ → 1 ≤ D₂ →
        (P : ℝ) / 4 ≤ (A₁ : ℝ) * (B₁ : ℝ) →
        (A₂ : ℝ) * (B₂ : ℝ) ≤ 4 * (P' : ℝ) →
        (B₂ : ℝ) * (2 * (D₁ : ℝ)) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) →
        (A₂ : ℝ) * (2 * (D₂ : ℝ)) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) →
        (A₁ : ℝ) * (B₁ : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ) →
        0 ≤ C_w →
        (∀ a ∈ Finset.Ico A₁ A₂, |f_a a| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ b ∈ Finset.Ico B₁ B₂, |f_b b| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ d₁ ∈ Finset.Ico D₁ (2 * D₁), |g₁ d₁| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ d₂ ∈ Finset.Ico D₂ (2 * D₂), |g₂ d₂| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
        |∑ a ∈ Finset.Ico A₁ A₂,
            ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P < a * b ∧ a * b ≤ P'),
              ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
                f_a a * f_b b * g₁ d₁ * g₂ d₂ *
                  ((((Finset.Ioc X (X + H)).filter (fun k ↦ a * b * d₁ * d₂ ∣ k)).card : ℝ) -
                    (H : ℝ) / ((a * b * d₁ * d₂ : ℕ) : ℝ))| ≤
          C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ))
    (hCcr_nn : 0 ≤ C_cr)
    {η c_z : ℝ} (hη : 0 < η) (hcz : 0 < c_z)
    {C_w C_div5 : ℝ} (hCw1 : 1 ≤ C_w) (hCdiv5 : 0 ≤ C_div5)
    (hdiv_4 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_w * (k : ℝ) ^ (1 / 4000 : ℝ))
    (hdiv_5 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div5 * (k : ℝ) ^ (c_z / 12 : ℝ))
    {C_box : ℕ}
    {X P₀ P₁ A₁ A₂ B₁ B₂ : ℕ} {D_P : ℝ}
    (hX : X₀_cr ≤ X) (hX10 : 10 ≤ X)
    (hz₀ : 2 ≤ ⌊(X : ℝ) ^ c_z⌋₊)
    (hz : ⌊(X : ℝ) ^ c_z⌋₊ ≤ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊)
    (hDlo1 : 1 ≤ ⌊(X : ℝ) ^ (5 / 10000 : ℝ)⌋₊)
    (hP0 : 1 ≤ P₀) (hP01 : P₀ < P₁) (hP1_2 : P₁ ≤ 2 * P₀)
    (hDP1 : 1 ≤ D_P) (hz₀_DP : (⌊(X : ℝ) ^ c_z⌋₊ : ℝ) ≤ D_P)
    (hDP_le_Dhi : D_P ≤ (X : ℝ) ^ (585 / 1000 : ℝ))
    (hDP_P1 : D_P * (P₁ : ℝ) ≤ (X : ℝ) ^ (585 / 1000 : ℝ))
    (hA1 : 1 ≤ A₁) (hA12 : A₁ ≤ A₂) (hA2_2A1 : A₂ ≤ 2 * A₁)
    (hB1 : 1 ≤ B₁) (hB12 : B₁ ≤ B₂) (hB2_2B1 : B₂ ≤ 2 * B₁)
    (hAB_lo : (P₀ : ℝ) / 4 ≤ (A₁ : ℝ) * (B₁ : ℝ))
    (hAB_hi : (A₂ : ℝ) * (B₂ : ℝ) ≤ 4 * (P₁ : ℝ))
    (hA2_hi : (A₂ : ℝ) ≤ 4 * (X : ℝ) ^ (21355 / 100000 : ℝ))
    (hB2_hi : (B₂ : ℝ) ≤ 2 * (X : ℝ) ^ (372 / 1000 : ℝ))
    (hB2_ev : 4 * (X : ℝ) ^ (3725 / 10000 : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ))
    (hA2_ev1 : 8 * (X : ℝ) ^ (21355 / 100000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hA2_ev2 : 16 * (X : ℝ) ^ (2105 / 10000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hAB_ev : 4 * (X : ℝ) ^ (5855 / 10000 : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ))
    (hCbox : (expBoxCount ⌊(X : ℝ) ^ c_z⌋₊ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ η + 2) ^
      (Nat.floor (Real.log ((X : ℝ) ^ (585 / 1000 : ℝ)) / Real.log (⌊(X : ℝ) ^ c_z⌋₊ : ℝ)) + 1) ≤ C_box)
    (f_a f_b : ℕ → ℝ) (W_ab : ℝ) (hWab : 0 ≤ W_ab)
    (hf_a : ∀ a ∈ Finset.Ico A₁ A₂, |f_a a| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hf_b : ∀ b ∈ Finset.Ico B₁ B₂, |f_b b| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hfab : ∀ a ∈ Finset.Ico A₁ A₂, ∀ b ∈ Finset.Ico B₁ B₂, |f_a a * f_b b| ≤ W_ab) :
    let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
    let A : Finset ℕ := Finset.Ioc X (X + H)
    let D_lo : ℝ := (X : ℝ) ^ (5 / 10000 : ℝ)
    let D_hi : ℝ := (X : ℝ) ^ (585 / 1000 : ℝ)
    let z₀ : ℕ := ⌊(X : ℝ) ^ c_z⌋₊
    let z : ℕ := ⌊D_hi ^ (1 / 4 : ℝ)⌋₊
    let E : ℕ → ℝ := expBoxUpper z₀ z η
    |∑ a ∈ Finset.Ico A₁ A₂,
        ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
          f_a a * f_b b *
            ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                  (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ)))| ≤
      (C_box : ℝ) * (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
        (W_ab * (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
          W_ab * (1 + Real.log (X : ℝ)) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ)))) := by
  intro H A D_lo D_hi z₀ z E
  have hX1 : 1 ≤ X := by omega
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hDlo_le : (⌊D_lo⌋₊ : ℝ) ≤ D_lo := Nat.floor_le (by positivity)
  have h2BD_le : 2 * (B₂ : ℝ) * (⌊D_lo⌋₊ : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) := by
    calc
      2 * (B₂ : ℝ) * (⌊D_lo⌋₊ : ℝ)
        ≤ 2 * (2 * (X : ℝ) ^ (372 / 1000 : ℝ)) * D_lo := by gcongr
      _ = 4 * ((X : ℝ) ^ (372 / 1000 : ℝ) * (X : ℝ) ^ (5 / 10000 : ℝ)) := by dsimp [D_lo]; ring
      _ = 4 * (X : ℝ) ^ (3725 / 10000 : ℝ) := by
            rw [← Real.rpow_add hX_pos]; congr 2; norm_num
      _ ≤ (X : ℝ) ^ (375 / 1000 : ℝ) := hB2_ev
  set M₀ : ℝ := min D_P ((X : ℝ) ^ (375 / 1000 : ℝ) / (2 * (B₂ : ℝ) * (⌊D_lo⌋₊ : ℝ)))
  set R₀ : ℝ := D_P / M₀
  have hB2_pos : (0 : ℝ) < (B₂ : ℝ) := by exact_mod_cast (by omega : 0 < B₂)
  have hDlo_pos' : 0 < ⌊D_lo⌋₊ := Nat.lt_of_succ_le hDlo1
  have hDlo_rpos : (0 : ℝ) < (⌊D_lo⌋₊ : ℝ) := by exact_mod_cast hDlo_pos'
  have hdenom_pos : (0 : ℝ) < 2 * (B₂ : ℝ) * (⌊D_lo⌋₊ : ℝ) := by positivity
  have hM₀1 : 1 ≤ M₀ := by
    refine le_min hDP1 ?_
    rw [le_div_iff₀ hdenom_pos, one_mul]
    exact h2BD_le
  have hR₀1 : 1 ≤ R₀ := by
    rw [le_div_iff₀ (zero_lt_one.trans_le hM₀1), one_mul]
    exact min_le_left _ _
  have hMR : M₀ * R₀ = D_P := mul_div_cancel₀ _ (zero_lt_one.trans_le hM₀1).ne'
  have hBD1 : (B₂ : ℝ) * (2 * ((⌊D_lo⌋₊ : ℝ) * M₀)) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) := by
    have hM_le : M₀ ≤ (X : ℝ) ^ (375 / 1000 : ℝ) / (2 * (B₂ : ℝ) * (⌊D_lo⌋₊ : ℝ)) := min_le_right _ _
    calc
      (B₂ : ℝ) * (2 * ((⌊D_lo⌋₊ : ℝ) * M₀))
        = (2 * (B₂ : ℝ) * (⌊D_lo⌋₊ : ℝ)) * M₀ := by ring
      _ ≤ (2 * (B₂ : ℝ) * (⌊D_lo⌋₊ : ℝ)) * ((X : ℝ) ^ (375 / 1000 : ℝ) / (2 * (B₂ : ℝ) * (⌊D_lo⌋₊ : ℝ))) :=
            mul_le_mul_of_nonneg_left hM_le hdenom_pos.le
      _ = (X : ℝ) ^ (375 / 1000 : ℝ) := mul_div_cancel₀ _ hdenom_pos.ne'
  have hAD2 : (A₂ : ℝ) * (2 * R₀) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) := by
    by_cases hle : D_P ≤ (X : ℝ) ^ (375 / 1000 : ℝ) / (2 * (B₂ : ℝ) * (⌊D_lo⌋₊ : ℝ))
    · have hM_eq : M₀ = D_P := min_eq_left hle
      have hR_eq : R₀ = 1 := by dsimp [R₀]; rw [hM_eq, div_self (zero_lt_one.trans_le hDP1).ne']
      rw [hR_eq]
      calc
        (A₂ : ℝ) * (2 * 1) ≤ (4 * (X : ℝ) ^ (21355 / 100000 : ℝ)) * 2 := by linarith [hA2_hi]
        _ = 8 * (X : ℝ) ^ (21355 / 100000 : ℝ) := by ring
        _ ≤ (X : ℝ) ^ (214 / 1000 : ℝ) := hA2_ev1
    · have hM_eq : M₀ = (X : ℝ) ^ (375 / 1000 : ℝ) / (2 * (B₂ : ℝ) * (⌊D_lo⌋₊ : ℝ)) :=
        min_eq_right (le_of_not_ge hle)
      have hR_eq : R₀ = D_P * (2 * (B₂ : ℝ) * (⌊D_lo⌋₊ : ℝ)) / (X : ℝ) ^ (375 / 1000 : ℝ) := by
        dsimp [R₀]; rw [hM_eq]; field_simp
      rw [hR_eq]
      calc
        (A₂ : ℝ) * (2 * (D_P * (2 * (B₂ : ℝ) * (⌊D_lo⌋₊ : ℝ)) / (X : ℝ) ^ (375 / 1000 : ℝ)))
          = 4 * ((A₂ : ℝ) * (B₂ : ℝ)) * D_P * (⌊D_lo⌋₊ : ℝ) / (X : ℝ) ^ (375 / 1000 : ℝ) := by ring
        _ ≤ 4 * (4 * (P₁ : ℝ)) * D_P * D_lo / (X : ℝ) ^ (375 / 1000 : ℝ) := by gcongr
        _ = 16 * (D_P * (P₁ : ℝ)) * D_lo / (X : ℝ) ^ (375 / 1000 : ℝ) := by ring
        _ ≤ 16 * (X : ℝ) ^ (585 / 1000 : ℝ) * D_lo / (X : ℝ) ^ (375 / 1000 : ℝ) := by gcongr
        _ = 16 * (X : ℝ) ^ (2105 / 10000 : ℝ) := by
              dsimp [D_lo]
              rw [mul_assoc, ← Real.rpow_add hX_pos, mul_div_assoc, ← Real.rpow_sub hX_pos]
              congr 2; norm_num
        _ ≤ (X : ℝ) ^ (214 / 1000 : ℝ) := hA2_ev2
  have hABDR : (A₁ : ℝ) * (B₁ : ℝ) * ((⌊D_lo⌋₊ : ℝ) * M₀) * R₀ ≤ (X : ℝ) ^ (586 / 1000 : ℝ) := by
    have hA12r : (A₁ : ℝ) ≤ (A₂ : ℝ) := by exact_mod_cast hA12
    have hB12r : (B₁ : ℝ) ≤ (B₂ : ℝ) := by exact_mod_cast hB12
    calc
      (A₁ : ℝ) * (B₁ : ℝ) * ((⌊D_lo⌋₊ : ℝ) * M₀) * R₀
        = ((A₁ : ℝ) * (B₁ : ℝ)) * (⌊D_lo⌋₊ : ℝ) * (M₀ * R₀) := by ring
      _ ≤ ((A₂ : ℝ) * (B₂ : ℝ)) * D_lo * D_P := by rw [hMR]; gcongr
      _ ≤ (4 * (P₁ : ℝ)) * D_lo * D_P := by gcongr
      _ = 4 * ((D_P * (P₁ : ℝ)) * D_lo) := by ring
      _ ≤ 4 * ((X : ℝ) ^ (585 / 1000 : ℝ) * D_lo) := by gcongr
      _ = 4 * (X : ℝ) ^ (5855 / 10000 : ℝ) := by
            dsimp [D_lo]; rw [← Real.rpow_add hX_pos]; congr 2; norm_num
      _ ≤ (X : ℝ) ^ (586 / 1000 : ℝ) := hAB_ev
  have hCbox_DP : (expBoxCount z₀ z η + 2) ^ (Nat.floor (Real.log D_P / Real.log (z₀ : ℝ)) + 1) ≤ C_box := by
    have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
    have hDP_pos : 0 < D_P := zero_lt_one.trans_le hDP1
    have hL_le : Nat.floor (Real.log D_P / Real.log (z₀ : ℝ)) ≤
        Nat.floor (Real.log D_hi / Real.log (z₀ : ℝ)) :=
      Nat.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log hDP_pos hDP_le_Dhi) hlogz₀_pos.le)
    have hL_le' : Nat.floor (Real.log D_P / Real.log (z₀ : ℝ)) + 1 ≤
        Nat.floor (Real.log ((X : ℝ) ^ (585 / 1000 : ℝ)) / Real.log (⌊(X : ℝ) ^ c_z⌋₊ : ℝ)) + 1 := by
      simpa only [D_hi, z₀] using Nat.succ_le_succ hL_le
    exact (Nat.pow_le_pow_right (by omega) hL_le').trans hCbox
  obtain ⟨hB_mono, hB_ge, hidx_mono, hidx_range, _, hidx_le, _⟩ := expBox_properties hz₀ hz hη
  obtain ⟨⟨U, hU_card, hU_prop, hU_sum⟩, _⟩ := riBox_rough_partition_into_boxTuples hz₀ hz hη hz₀_DP
  set idx := expBoxIdx z₀ z η
  set S_lo := riUpperSet D_lo z₀
  have hSlo : ∀ d ∈ S_lo, 1 ≤ d ∧ d ≤ ⌊D_lo⌋₊ := fun d hd ↦ by
    simp only [S_lo, riUpperSet, Finset.mem_filter, Finset.mem_Icc] at hd
    exact hd.1
  have hsum_U :
      (∑ a ∈ Finset.Ico A₁ A₂,
          ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
            f_a a * f_b b *
              ∑ d_lo ∈ S_lo, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                  ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                    (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ)))) =
        ∑ T ∈ U, ∑ a ∈ Finset.Ico A₁ A₂,
          ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
            f_a a * f_b b *
              ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
                (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                  ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                    (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ))) := by
    have h1 : ∀ a b d_lo : ℕ,
        (∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
              ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ)))) =
          ∑ T ∈ U, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
              ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ))) := fun a b d_lo ↦
      hU_sum _
    have h2 :
        (∑ a ∈ Finset.Ico A₁ A₂,
            ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
              f_a a * f_b b *
                ∑ d_lo ∈ S_lo, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                  (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                    ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                      (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ)))) =
          ∑ a ∈ Finset.Ico A₁ A₂,
            ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
              ∑ T ∈ U, f_a a * f_b b *
                ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
                  (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                    ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                      (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ))) := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have h3 :
          (∑ d_lo ∈ S_lo, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                  (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ)))) =
            ∑ T ∈ U, ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                  (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ))) := by
        simp_rw [h1 a b]
        exact Finset.sum_comm
      rw [h3, Finset.mul_sum]
    rw [h2]
    have h4 :
        (∑ a ∈ Finset.Ico A₁ A₂,
            ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
              ∑ T ∈ U, f_a a * f_b b *
                ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
                  (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                    ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                      (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ)))) =
          ∑ a ∈ Finset.Ico A₁ A₂, ∑ T ∈ U,
            ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
              f_a a * f_b b *
                ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
                  (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                    ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                      (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ))) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [h4, Finset.sum_comm]
  rw [hsum_U]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hMmax_le_X : ⌊(⌊D_lo⌋₊ : ℝ) * M₀⌋₊ ≤ X := by
    refine Nat.floor_le_of_le ?_
    have hB2_1 : (1 : ℝ) ≤ (B₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ B₂)
    calc
      (⌊D_lo⌋₊ : ℝ) * M₀ ≤ (B₂ : ℝ) * (2 * ((⌊D_lo⌋₊ : ℝ) * M₀)) := by
            have hnn : 0 ≤ (⌊D_lo⌋₊ : ℝ) * M₀ := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hM₀1)
            calc (⌊D_lo⌋₊ : ℝ) * M₀ = 1 * (1 * ((⌊D_lo⌋₊ : ℝ) * M₀)) := by ring
              _ ≤ (B₂ : ℝ) * (2 * ((⌊D_lo⌋₊ : ℝ) * M₀)) := by gcongr; norm_num
      _ ≤ (X : ℝ) ^ (375 / 1000 : ℝ) := hBD1
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _
  have hRmax_le_X : ⌊R₀⌋₊ ≤ X := by
    refine Nat.floor_le_of_le ?_
    have hA2_1 : (1 : ℝ) ≤ (A₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ A₂)
    calc
      R₀ ≤ (A₂ : ℝ) * (2 * R₀) := by
            have hnn : 0 ≤ R₀ := zero_le_one.trans hR₀1
            calc R₀ = 1 * (1 * R₀) := by ring
              _ ≤ (A₂ : ℝ) * (2 * R₀) := by gcongr; norm_num
      _ ≤ (X : ℝ) ^ (214 / 1000 : ℝ) := hAD2
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _
  have hA2_le_X : A₂ ≤ X := by
    have h1 : (A₂ : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) := by
      have h2 : (A₂ : ℝ) ≤ (A₂ : ℝ) * (2 * R₀) := by
        have h1R : 1 ≤ 2 * R₀ := by linarith [hR₀1]
        calc (A₂ : ℝ) = (A₂ : ℝ) * 1 := (mul_one _).symm
          _ ≤ (A₂ : ℝ) * (2 * R₀) := mul_le_mul_of_nonneg_left h1R (Nat.cast_nonneg _)
      exact h2.trans hAD2
    have h1_X : (A₂ : ℝ) ≤ (X : ℝ) := h1.trans (by
      calc (X : ℝ) ^ (214 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _)
    exact_mod_cast h1_X
  have hB2_le_X : B₂ ≤ X := by
    have h1 : (B₂ : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) := by
      have h2 : (B₂ : ℝ) ≤ (B₂ : ℝ) * (2 * ((⌊D_lo⌋₊ : ℝ) * M₀)) := by
        have h1D : (1 : ℝ) ≤ (⌊D_lo⌋₊ : ℝ) := by exact_mod_cast hDlo1
        have h1M : (1 : ℝ) ≤ 2 * ((⌊D_lo⌋₊ : ℝ) * M₀) := by
          have := mul_le_mul h1D hM₀1 zero_le_one (Nat.cast_nonneg _)
          linarith
        calc (B₂ : ℝ) = (B₂ : ℝ) * 1 := (mul_one _).symm
          _ ≤ (B₂ : ℝ) * (2 * ((⌊D_lo⌋₊ : ℝ) * M₀)) := mul_le_mul_of_nonneg_left h1M (Nat.cast_nonneg _)
      exact h2.trans hBD1
    have h1_X : (B₂ : ℝ) ≤ (X : ℝ) := h1.trans (by
      calc (X : ℝ) ^ (375 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _)
    exact_mod_cast h1_X
  have hDP_le_X : ⌊D_P⌋₊ ≤ X := Nat.floor_le_of_le (hDP_le_Dhi.trans (by
    calc D_hi ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _))
  have hDlo_le_X : ⌊D_lo⌋₊ ≤ X := Nat.floor_le_of_le (by
    calc D_lo ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _)
  have hH_le_X : (H : ℝ) ≤ (X : ℝ) := by
    have h1 : (H : ℝ) ≤ 2 * Real.sqrt (X : ℝ) + 1 := by
      dsimp [H]; push_cast
      exact add_le_add (Nat.floor_le (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) le_rfl
    have h2s : Real.sqrt (X : ℝ) ≤ (X : ℝ) / 3 := by
      rw [Real.sqrt_le_left (div_nonneg hX_pos.le (by norm_num))]
      have hX9 : (9 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 9 ≤ X)
      calc
        (X : ℝ) = (X : ℝ) * 1 := (mul_one _).symm
        _ ≤ (X : ℝ) * ((X : ℝ) / 9) := mul_le_mul_of_nonneg_left (by linarith) hX_pos.le
        _ = ((X : ℝ) / 3) ^ 2 := by ring
    have hX10r : (10 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX10
    calc
      (H : ℝ) ≤ 2 * Real.sqrt (X : ℝ) + 1 := h1
      _ ≤ 2 * ((X : ℝ) / 3) + 1 := by linarith
      _ ≤ (X : ℝ) := by linarith
  have hdiv_n' : ∀ n ∈ Finset.Ioc X (X + (⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1)),
      (n.divisors.card : ℝ) ≤ C_div5 * (2 * (X : ℝ)) ^ (c_z / 12 : ℝ) := by
    intro n hn
    have hn_i := Finset.mem_Ioc.mp hn
    have hn1 : 1 ≤ n := by omega
    have hn_le_2X : (n : ℝ) ≤ 2 * (X : ℝ) := by
      have : (n : ℝ) ≤ (X : ℝ) + (H : ℝ) := by exact_mod_cast hn_i.2
      linarith [hH_le_X]
    exact (hdiv_5 n hn1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le_2X (div_nonneg hcz.le (by norm_num))) hCdiv5)
  have hT_bd : ∀ T ∈ U,
      |∑ a ∈ Finset.Ico A₁ A₂,
          ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
            f_a a * f_b b *
              ∑ d_lo ∈ S_lo, ∑ d_hi ∈ boxTupleSet ⌊D_P⌋₊ idx T,
                (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                  ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                    (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ)))| ≤
        ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
          (W_ab * (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
            W_ab * (1 + Real.log (X : ℝ)) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ))) := by
    intro T hT
    rcases hU_prop T hT with ⟨hT_pair, _, hT_j, hT_ri⟩
    obtain ⟨T_A, T_B, c, _, _, hc1, _, _, hbil_fac⟩ :=
      riBox_tuple_bilinear_factorization hT_pair hB_mono hB_ge
        (zero_lt_one.trans_le hDP1) hM₀1 hR₀1 hMR (Or.inl hT_ri) hidx_mono hidx_le
    obtain ⟨hm_le, hr_le, hfac⟩ := hbil_fac ⌊D_P⌋₊ le_rfl
    have hT_rough : ∀ d ∈ boxTupleSet ⌊D_P⌋₊ idx T, ∀ p ∈ d.primeFactors, z₀ ≤ p ∧ p < z := by
      intro d hd p hp
      have hd_m := Finset.mem_filter.mp hd
      have hp_ri : p ∈ riDescPrimes d := by simpa [riDescPrimes] using hp
      have hj_T : idx p ∈ T := by rw [← hd_m.2.2]; exact List.mem_map_of_mem hp_ri
      exact (hidx_range p).mp (hT_j (idx p) hj_T)
    have htup := cross_vaughan_tuple_bound hcross hX hX1 hz₀ hz hP0 hP01 hP1_2
      hA1 hA12 hA2_2A1 hB1 hB12 hB2_2B1 hDP1 hM₀1 hR₀1 hMR hDlo1 hAB_lo hAB_hi hBD1 hAD2 hABDR
      hCw1 hWab (mul_nonneg hCdiv5 (Real.rpow_nonneg (mul_nonneg (by norm_num) hX_pos.le) _))
      (fun d₁ hd₁ ↦ by
        have hd₁_i := Finset.mem_Icc.mp hd₁
        have hd₁_X : (d₁ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hd₁_i.2.trans hMmax_le_X
        exact (hdiv_4 d₁ hd₁_i.1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hd₁_X (by norm_num)) (zero_le_one.trans hCw1)))
      hdiv_n' f_a f_b hf_a hf_b hfab S_lo hSlo idx T T_A T_B c hc1 hm_le hr_le hT_rough hfac
    refine htup.trans ?_
    have hlog_M : ((Nat.log 2 ⌊(⌊D_lo⌋₊ : ℝ) * M₀⌋₊ + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hMmax_le_X)
    have hlog_R : ((Nat.log 2 ⌊R₀⌋₊ + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hRmax_le_X)
    have hsq : ((Nat.log 2 ⌊(⌊D_lo⌋₊ : ℝ) * M₀⌋₊ + 1 : ℕ) : ℝ) *
        ((Nat.log 2 ⌊R₀⌋₊ + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul hlog_M hlog_R (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hterm_a :
        ((Nat.log 2 ⌊(⌊D_lo⌋₊ : ℝ) * M₀⌋₊ + 1 : ℕ) : ℝ) *
            ((Nat.log 2 ⌊R₀⌋₊ + 1 : ℕ) : ℝ) * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) ≤
          ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by
      have hconst_nn : 0 ≤ C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) :=
        mul_nonneg (mul_nonneg hCcr_nn (pow_nonneg (zero_le_one.trans hCw1) 4))
          (Real.rpow_nonneg hX_pos.le _)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hsq hconst_nn
    have hA2_pos : (0 : ℝ) < (A₂ : ℝ) := by exact_mod_cast (by omega : 0 < A₂)
    have hDlo_pos2 : 0 < ⌊D_lo⌋₊ := Nat.lt_of_succ_le hDlo1
    have hDP_pos2 : 0 < ⌊D_P⌋₊ := Nat.lt_of_succ_le (Nat.le_floor hDP1)
    have hlog_A2 : 1 + Real.log (A₂ : ℝ) ≤ 1 + Real.log (X : ℝ) :=
      add_le_add le_rfl (Real.log_le_log hA2_pos (by exact_mod_cast hA2_le_X))
    have hlog_B2 : 1 + Real.log (B₂ : ℝ) ≤ 1 + Real.log (X : ℝ) :=
      add_le_add le_rfl (Real.log_le_log hB2_pos (by exact_mod_cast hB2_le_X))
    have hlog_Dlo : 1 + Real.log (⌊D_lo⌋₊ : ℝ) ≤ 1 + Real.log (X : ℝ) :=
      add_le_add le_rfl (Real.log_le_log (by exact_mod_cast hDlo_pos2) (by exact_mod_cast hDlo_le_X))
    have hlog_DP : 1 + Real.log (⌊D_P⌋₊ : ℝ) ≤ 1 + Real.log (X : ℝ) :=
      add_le_add le_rfl (Real.log_le_log (by exact_mod_cast hDP_pos2) (by exact_mod_cast hDP_le_X))
    have hlogA2_nn : 0 ≤ 1 + Real.log (A₂ : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ A₂)))
    have hlogB2_nn : 0 ≤ 1 + Real.log (B₂ : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B₂)))
    have hlogDlo_nn : 0 ≤ 1 + Real.log (⌊D_lo⌋₊ : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hDlo1))
    have hlogDP_nn : 0 ≤ 1 + Real.log (⌊D_P⌋₊ : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Nat.le_floor hDP1))
    have hlogX_nn : 0 ≤ 1 + Real.log (X : ℝ) := add_nonneg zero_le_one (Real.log_nonneg hX_ge1)
    have hz₀_nn : 0 ≤ 2 * (H : ℝ) / (z₀ : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hterm_b :
        W_ab * (1 + Real.log (A₂ : ℝ)) * (1 + Real.log (B₂ : ℝ)) *
            (1 + Real.log (⌊D_lo⌋₊ : ℝ)) * ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (⌊D_P⌋₊ : ℝ)) ^ 2) ≤
          W_ab * (1 + Real.log (X : ℝ)) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ)) := by
      have hsq_hi : (1 + Real.log (⌊D_P⌋₊ : ℝ)) ^ 2 ≤ (1 + Real.log (X : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlogDP_nn hlog_DP 2
      have h5 :
          (1 + Real.log (A₂ : ℝ)) * (1 + Real.log (B₂ : ℝ)) *
              (1 + Real.log (⌊D_lo⌋₊ : ℝ)) * (1 + Real.log (⌊D_P⌋₊ : ℝ)) ^ 2 ≤
            (1 + Real.log (X : ℝ)) ^ 5 := by
        calc
          (1 + Real.log (A₂ : ℝ)) * (1 + Real.log (B₂ : ℝ)) *
              (1 + Real.log (⌊D_lo⌋₊ : ℝ)) * (1 + Real.log (⌊D_P⌋₊ : ℝ)) ^ 2
            ≤ (1 + Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) *
                (1 + Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 := by
                exact mul_le_mul
                  (mul_le_mul (mul_le_mul hlog_A2 hlog_B2 hlogB2_nn hlogX_nn) hlog_Dlo hlogDlo_nn
                    (mul_nonneg hlogX_nn hlogX_nn))
                  hsq_hi (sq_nonneg _) (mul_nonneg (mul_nonneg hlogX_nn hlogX_nn) hlogX_nn)
          _ = (1 + Real.log (X : ℝ)) ^ 5 := by ring
      calc
        W_ab * (1 + Real.log (A₂ : ℝ)) * (1 + Real.log (B₂ : ℝ)) *
            (1 + Real.log (⌊D_lo⌋₊ : ℝ)) * ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (⌊D_P⌋₊ : ℝ)) ^ 2)
          = W_ab * ((1 + Real.log (A₂ : ℝ)) * (1 + Real.log (B₂ : ℝ)) *
              (1 + Real.log (⌊D_lo⌋₊ : ℝ)) * (1 + Real.log (⌊D_P⌋₊ : ℝ)) ^ 2) *
              (2 * (H : ℝ) / (z₀ : ℝ)) := by ring
        _ ≤ W_ab * (1 + Real.log (X : ℝ)) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ)) := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hWab) hz₀_nn
    exact add_le_add hterm_a (add_le_add le_rfl hterm_b)
  have hRHS_nn : 0 ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
      (W_ab * (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
        W_ab * (1 + Real.log (X : ℝ)) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ))) := by
    refine add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hCcr_nn)
      (pow_nonneg (zero_le_one.trans hCw1) 4)) (Real.rpow_nonneg hX_pos.le _)) ?_
    refine add_nonneg (mul_nonneg (mul_nonneg hWab (pow_nonneg (mul_nonneg hCdiv5
      (Real.rpow_nonneg (mul_nonneg (by norm_num) hX_pos.le) _)) 5))
      (add_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _))) ?_
    exact mul_nonneg (mul_nonneg hWab (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hX_ge1)) 5))
      (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  calc
    ∑ T ∈ U, |∑ a ∈ Finset.Ico A₁ A₂, _|
      ≤ ∑ _T ∈ U, (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
          (W_ab * (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
            W_ab * (1 + Real.log (X : ℝ)) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ)))) :=
          Finset.sum_le_sum hT_bd
    _ = (U.card : ℝ) * (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
          (W_ab * (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
            W_ab * (1 + Real.log (X : ℝ)) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_box : ℝ) * _ := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hU_card.trans hCbox_DP) hRHS_nn

private lemma bound_cross_vaughan_dyadic_sum
    {X₀_cr : ℕ} {C_cr : ℝ}
    (hcross : ∀ (X : ℕ), X₀_cr ≤ X →
      ∀ (P P' A₁ A₂ B₁ B₂ D₁ D₂ : ℕ) (f_a f_b g₁ g₂ : ℕ → ℝ) (C_w : ℝ),
        1 ≤ P → P < P' → P' ≤ 2 * P →
        1 ≤ A₁ → A₁ ≤ A₂ → A₂ ≤ 2 * A₁ →
        1 ≤ B₁ → B₁ ≤ B₂ → B₂ ≤ 2 * B₁ →
        1 ≤ D₁ → 1 ≤ D₂ →
        (P : ℝ) / 4 ≤ (A₁ : ℝ) * (B₁ : ℝ) →
        (A₂ : ℝ) * (B₂ : ℝ) ≤ 4 * (P' : ℝ) →
        (B₂ : ℝ) * (2 * (D₁ : ℝ)) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) →
        (A₂ : ℝ) * (2 * (D₂ : ℝ)) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) →
        (A₁ : ℝ) * (B₁ : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ) →
        0 ≤ C_w →
        (∀ a ∈ Finset.Ico A₁ A₂, |f_a a| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ b ∈ Finset.Ico B₁ B₂, |f_b b| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ d₁ ∈ Finset.Ico D₁ (2 * D₁), |g₁ d₁| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ d₂ ∈ Finset.Ico D₂ (2 * D₂), |g₂ d₂| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
        |∑ a ∈ Finset.Ico A₁ A₂,
            ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P < a * b ∧ a * b ≤ P'),
              ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
                f_a a * f_b b * g₁ d₁ * g₂ d₂ *
                  ((((Finset.Ioc X (X + H)).filter (fun k ↦ a * b * d₁ * d₂ ∣ k)).card : ℝ) -
                    (H : ℝ) / ((a * b * d₁ * d₂ : ℕ) : ℝ))| ≤
          C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ))
    (hCcr_nn : 0 ≤ C_cr)
    {η c_z : ℝ} (hη : 0 < η) (hcz : 0 < c_z)
    {C_w C_div5 : ℝ} (hCw1 : 1 ≤ C_w) (hCdiv5 : 0 ≤ C_div5)
    (hdiv_4 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_w * (k : ℝ) ^ (1 / 4000 : ℝ))
    (hdiv_5 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div5 * (k : ℝ) ^ (c_z / 12 : ℝ))
    {C_box : ℕ}
    {X P₀ P₁ A_lo A_hi B_lo B_hi : ℕ} {D_P : ℝ}
    (hX : X₀_cr ≤ X) (hX10 : 10 ≤ X)
    (hz₀ : 2 ≤ ⌊(X : ℝ) ^ c_z⌋₊)
    (hz : ⌊(X : ℝ) ^ c_z⌋₊ ≤ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊)
    (hDlo1 : 1 ≤ ⌊(X : ℝ) ^ (5 / 10000 : ℝ)⌋₊)
    (hP0 : 1 ≤ P₀) (hP01 : P₀ < P₁) (hP1_2 : P₁ ≤ 2 * P₀)
    (hDP1 : 1 ≤ D_P) (hz₀_DP : (⌊(X : ℝ) ^ c_z⌋₊ : ℝ) ≤ D_P)
    (hDP_le_Dhi : D_P ≤ (X : ℝ) ^ (585 / 1000 : ℝ))
    (hDP_P1 : D_P * (P₁ : ℝ) ≤ (X : ℝ) ^ (585 / 1000 : ℝ))
    (hA_lo1 : 1 ≤ A_lo) (_hA_lohi : A_lo ≤ A_hi) (hAhi_X : A_hi ≤ X)
    (hB_lo1 : 1 ≤ B_lo) (_hB_lohi : B_lo ≤ B_hi) (hBhi_X : B_hi ≤ X)
    (hB2_ev : 4 * (X : ℝ) ^ (3725 / 10000 : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ))
    (hA2_ev1 : 8 * (X : ℝ) ^ (21355 / 100000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hA2_ev2 : 16 * (X : ℝ) ^ (2105 / 10000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hAB_ev : 4 * (X : ℝ) ^ (5855 / 10000 : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ))
    (hCbox : (expBoxCount ⌊(X : ℝ) ^ c_z⌋₊ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ η + 2) ^
      (Nat.floor (Real.log ((X : ℝ) ^ (585 / 1000 : ℝ)) / Real.log (⌊(X : ℝ) ^ c_z⌋₊ : ℝ)) + 1) ≤ C_box)
    (keep : ℕ → ℕ → Prop) [DecidableRel keep]
    (hblock_ab : ∀ k_a k_b : ℕ,
      k_a ∈ Finset.range (Nat.log 2 A_hi + 1) →
      k_b ∈ Finset.range (Nat.log 2 B_hi + 1) →
      keep k_a k_b →
      (∃ a ∈ Finset.Ico (2 ^ k_a) (min (2 * 2 ^ k_a) (A_hi + 1)),
        ∃ b ∈ Finset.Ico (2 ^ k_b) (min (2 * 2 ^ k_b) (B_hi + 1)),
          A_lo ≤ a ∧ B_lo ≤ b ∧ P₀ < a * b ∧ a * b ≤ P₁) →
      (min (2 * 2 ^ k_a) (A_hi + 1) : ℝ) ≤ 4 * (X : ℝ) ^ (21355 / 100000 : ℝ) ∧
        (min (2 * 2 ^ k_b) (B_hi + 1) : ℝ) ≤ 2 * (X : ℝ) ^ (372 / 1000 : ℝ))
    (f_a f_b : ℕ → ℝ) (W_ab : ℝ) (hWab : 0 ≤ W_ab)
    (hf_a : ∀ a ∈ Finset.Icc A_lo A_hi, |f_a a| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hf_b : ∀ b ∈ Finset.Icc B_lo B_hi, |f_b b| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hfab : ∀ a ∈ Finset.Icc A_lo A_hi, ∀ b ∈ Finset.Icc B_lo B_hi, |f_a a * f_b b| ≤ W_ab) :
    let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
    let A : Finset ℕ := Finset.Ioc X (X + H)
    let D_lo : ℝ := (X : ℝ) ^ (5 / 10000 : ℝ)
    let D_hi : ℝ := (X : ℝ) ^ (585 / 1000 : ℝ)
    let z₀ : ℕ := ⌊(X : ℝ) ^ c_z⌋₊
    let z : ℕ := ⌊D_hi ^ (1 / 4 : ℝ)⌋₊
    let E : ℕ → ℝ := expBoxUpper z₀ z η
    |∑ k_a ∈ Finset.range (Nat.log 2 A_hi + 1),
        ∑ k_b ∈ Finset.range (Nat.log 2 B_hi + 1),
          if keep k_a k_b then
            ∑ a ∈ (Finset.Ico (2 ^ k_a) (min (2 * 2 ^ k_a) (A_hi + 1))).filter (A_lo ≤ ·),
              ∑ b ∈ ((Finset.Ico (2 ^ k_b) (min (2 * 2 ^ k_b) (B_hi + 1))).filter (B_lo ≤ ·)).filter
                  (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                f_a a * f_b b *
                  ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                    (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                      ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                        (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ)))
          else 0| ≤
      ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * ((C_box : ℝ) *
        (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
          (W_ab * (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
            W_ab * (1 + Real.log (X : ℝ)) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ))))) := by
  intro H A D_lo D_hi z₀ z E
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  set B_term : ℝ := (C_box : ℝ) *
    (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
      (W_ab * (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
        W_ab * (1 + Real.log (X : ℝ)) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ))))
  have hB_nn : 0 ≤ B_term := by
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    refine add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hCcr_nn)
      (pow_nonneg (zero_le_one.trans hCw1) 4)) (Real.rpow_nonneg hX_pos.le _)) ?_
    refine add_nonneg (mul_nonneg (mul_nonneg hWab (pow_nonneg (mul_nonneg hCdiv5
      (Real.rpow_nonneg (mul_nonneg (by norm_num) hX_pos.le) _)) 5))
      (add_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _))) ?_
    exact mul_nonneg (mul_nonneg hWab (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hX_ge1)) 5))
      (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hka_bd : ∀ k_a ∈ Finset.range (Nat.log 2 A_hi + 1),
      |∑ k_b ∈ Finset.range (Nat.log 2 B_hi + 1),
          if keep k_a k_b then
            ∑ a ∈ (Finset.Ico (2 ^ k_a) (min (2 * 2 ^ k_a) (A_hi + 1))).filter (A_lo ≤ ·),
              ∑ b ∈ ((Finset.Ico (2 ^ k_b) (min (2 * 2 ^ k_b) (B_hi + 1))).filter (B_lo ≤ ·)).filter
                  (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                f_a a * f_b b *
                  ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                    (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                      ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                        (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ)))
          else 0| ≤
        ((Nat.log 2 B_hi + 1 : ℕ) : ℝ) * B_term := by
    intro k_a hka
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hkb_bd : ∀ k_b ∈ Finset.range (Nat.log 2 B_hi + 1),
        |if keep k_a k_b then
            ∑ a ∈ (Finset.Ico (2 ^ k_a) (min (2 * 2 ^ k_a) (A_hi + 1))).filter (A_lo ≤ ·),
              ∑ b ∈ ((Finset.Ico (2 ^ k_b) (min (2 * 2 ^ k_b) (B_hi + 1))).filter (B_lo ≤ ·)).filter
                  (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                f_a a * f_b b *
                  ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                    (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                      ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                        (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ)))
          else 0| ≤ B_term := by
      intro k_b hkb
      by_cases hkeep : keep k_a k_b
      · rw [if_pos hkeep]
        set A₁ := 2 ^ k_a
        set A₂ := min (2 * 2 ^ k_a) (A_hi + 1)
        set B₁ := 2 ^ k_b
        set B₂ := min (2 * 2 ^ k_b) (B_hi + 1)
        by_cases hinter : ∃ a ∈ Finset.Ico A₁ A₂, ∃ b ∈ Finset.Ico B₁ B₂,
            A_lo ≤ a ∧ B_lo ≤ b ∧ P₀ < a * b ∧ a * b ≤ P₁
        · obtain ⟨a₀, ha₀, b₀, hb₀, ha₀_lo, hb₀_lo, hP_lo, hP_hi⟩ := hinter
          obtain ⟨hA2_hi_raw, hB2_hi_raw⟩ := hblock_ab k_a k_b hka hkb hkeep
            ⟨a₀, ha₀, b₀, hb₀, ha₀_lo, hb₀_lo, hP_lo, hP_hi⟩
          have hA2_hi : (A₂ : ℝ) ≤ 4 * (X : ℝ) ^ (21355 / 100000 : ℝ) := by
            have hcast : (A₂ : ℝ) = min (2 * (2 : ℝ) ^ k_a) ((A_hi : ℝ) + 1) := by
              dsimp [A₂]; rw [Nat.cast_min]; push_cast; rfl
            rw [hcast]; exact hA2_hi_raw
          have hB2_hi : (B₂ : ℝ) ≤ 2 * (X : ℝ) ^ (372 / 1000 : ℝ) := by
            have hcast : (B₂ : ℝ) = min (2 * (2 : ℝ) ^ k_b) ((B_hi : ℝ) + 1) := by
              dsimp [B₂]; rw [Nat.cast_min]; push_cast; rfl
            rw [hcast]; exact hB2_hi_raw
          have hka_le : A₁ ≤ A_hi := Nat.pow_le_of_le_log (by omega)
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hka))
          have hkb_le : B₁ ≤ B_hi := Nat.pow_le_of_le_log (by omega)
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkb))
          have hA1_pos : 1 ≤ A₁ := Nat.one_le_pow k_a 2 (by norm_num)
          have hB1_pos : 1 ≤ B₁ := Nat.one_le_pow k_b 2 (by norm_num)
          have hA12 : A₁ ≤ A₂ := le_min (by omega) (by omega)
          have hB12 : B₁ ≤ B₂ := le_min (by omega) (by omega)
          have hA2_2A1 : A₂ ≤ 2 * A₁ := min_le_left _ _
          have hB2_2B1 : B₂ ≤ 2 * B₁ := min_le_left _ _
          have ha₀_i := Finset.mem_Ico.mp ha₀
          have hb₀_i := Finset.mem_Ico.mp hb₀
          have hAB_lo : (P₀ : ℝ) / 4 ≤ (A₁ : ℝ) * (B₁ : ℝ) := by
            have h1 : P₀ < a₀ * b₀ := hP_lo
            have h2 : a₀ * b₀ < A₂ * B₂ := Nat.mul_lt_mul_of_lt_of_le' ha₀_i.2 hb₀_i.2.le (by omega)
            have h3 : A₂ * B₂ ≤ 4 * (A₁ * B₁) := by
              calc A₂ * B₂ ≤ (2 * A₁) * (2 * B₁) := Nat.mul_le_mul hA2_2A1 hB2_2B1
                _ = 4 * (A₁ * B₁) := by ring
            have h4 : (P₀ : ℝ) ≤ 4 * ((A₁ : ℝ) * (B₁ : ℝ)) := by exact_mod_cast (by omega : P₀ ≤ 4 * (A₁ * B₁))
            linarith
          have hAB_hi : (A₂ : ℝ) * (B₂ : ℝ) ≤ 4 * (P₁ : ℝ) := by
            have h1 : A₁ * B₁ ≤ a₀ * b₀ := Nat.mul_le_mul ha₀_i.1 hb₀_i.1
            have h2 : A₂ * B₂ ≤ 4 * P₁ := by
              calc A₂ * B₂ ≤ (2 * A₁) * (2 * B₁) := Nat.mul_le_mul hA2_2A1 hB2_2B1
                _ = 4 * (A₁ * B₁) := by ring
                _ ≤ 4 * (a₀ * b₀) := Nat.mul_le_mul_left 4 h1
                _ ≤ 4 * P₁ := Nat.mul_le_mul_left 4 hP_hi
            exact_mod_cast h2
          let f_a' : ℕ → ℝ := fun a ↦ if A_lo ≤ a then f_a a else 0
          let f_b' : ℕ → ℝ := fun b ↦ if B_lo ≤ b then f_b b else 0
          have heq_f :
              (∑ a ∈ (Finset.Ico A₁ A₂).filter (A_lo ≤ ·),
                  ∑ b ∈ ((Finset.Ico B₁ B₂).filter (B_lo ≤ ·)).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                    f_a a * f_b b *
                      ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                        (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                          ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                            (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ)))) =
                ∑ a ∈ Finset.Ico A₁ A₂,
                  ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                    f_a' a * f_b' b *
                      ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                        (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                          ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                            (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ))) := by
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico A₁ A₂) (A_lo ≤ ·)]
            have hz1 :
                (∑ a ∈ (Finset.Ico A₁ A₂).filter (fun a ↦ ¬ A_lo ≤ a),
                    ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                      f_a' a * f_b' b *
                        ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                          (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                            ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                              (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ)))) = 0 :=
              Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun _ _ ↦ by
                dsimp [f_a']; rw [ite_eq_right (Finset.mem_filter.mp ha).2, zero_mul, zero_mul]
            rw [hz1, add_zero]
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            have ha_lo : A_lo ≤ a := (Finset.mem_filter.mp ha).2
            rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁))
              (B_lo ≤ ·)]
            have hz2 :
                (∑ b ∈ ((Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁)).filter (fun b ↦ ¬ B_lo ≤ b),
                    f_a' a * f_b' b *
                      ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                        (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                          ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                            (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ)))) = 0 :=
              Finset.sum_eq_zero fun b hb ↦ by
                dsimp [f_b']; rw [ite_eq_right (Finset.mem_filter.mp hb).2, mul_zero, zero_mul]
            rw [hz2, add_zero]
            have hfilt_b :
                ((Finset.Ico B₁ B₂).filter (B_lo ≤ ·)).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁) =
                  ((Finset.Ico B₁ B₂).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁)).filter (B_lo ≤ ·) := by
              ext b; simp only [Finset.mem_filter]; tauto
            rw [hfilt_b]
            refine Finset.sum_congr rfl fun b hb ↦ ?_
            have hb_lo : B_lo ≤ b := (Finset.mem_filter.mp hb).2
            dsimp [f_a', f_b']; rw [if_pos ha_lo, if_pos hb_lo]
          rw [heq_f]
          refine (cross_vaughan_block_bound hcross hCcr_nn hη hcz hCw1 hCdiv5 hdiv_4 hdiv_5
            hX hX10 hz₀ hz hDlo1 hP0 hP01 hP1_2 hDP1 hz₀_DP hDP_le_Dhi hDP_P1
            hA1_pos hA12 hA2_2A1 hB1_pos hB12 hB2_2B1 hAB_lo hAB_hi hA2_hi hB2_hi
            hB2_ev hA2_ev1 hA2_ev2 hAB_ev hCbox f_a' f_b' W_ab hWab ?_ ?_ ?_).trans_eq rfl
          · intro a ha
            have ha_i := Finset.mem_Ico.mp ha
            dsimp [f_a']; split_ifs with h
            · exact hf_a a (Finset.mem_Icc.mpr ⟨h, by have := lt_min_iff.mp ha_i.2; omega⟩)
            · rw [abs_zero]; exact mul_nonneg (zero_le_one.trans hCw1) (Real.rpow_nonneg hX_pos.le _)
          · intro b hb
            have hb_i := Finset.mem_Ico.mp hb
            dsimp [f_b']; split_ifs with h
            · exact hf_b b (Finset.mem_Icc.mpr ⟨h, by have := lt_min_iff.mp hb_i.2; omega⟩)
            · rw [abs_zero]; exact mul_nonneg (zero_le_one.trans hCw1) (Real.rpow_nonneg hX_pos.le _)
          · intro a ha b hb
            have ha_i := Finset.mem_Ico.mp ha
            have hb_i := Finset.mem_Ico.mp hb
            dsimp [f_a', f_b']; split_ifs with ha_ok hb_ok
            · exact hfab a (Finset.mem_Icc.mpr ⟨ha_ok, by have := lt_min_iff.mp ha_i.2; omega⟩)
                b (Finset.mem_Icc.mpr ⟨hb_ok, by have := lt_min_iff.mp hb_i.2; omega⟩)
            · rw [mul_zero, abs_zero]; exact hWab
            · rw [zero_mul, abs_zero]; exact hWab
            · rw [zero_mul, abs_zero]; exact hWab
        · have hemp :
              (∑ a ∈ (Finset.Ico A₁ A₂).filter (A_lo ≤ ·),
                  ∑ b ∈ ((Finset.Ico B₁ B₂).filter (B_lo ≤ ·)).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                    f_a a * f_b b *
                      ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                        (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                          ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                            (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ)))) = 0 :=
            Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by
              exfalso
              have haf := Finset.mem_filter.mp ha
              have hbf := Finset.mem_filter.mp hb
              have hbf1 := Finset.mem_filter.mp hbf.1
              exact hinter ⟨a, haf.1, b, hbf1.1, haf.2, hbf1.2, hbf.2⟩
          rw [hemp, abs_zero]; exact hB_nn
      · rw [if_neg hkeep, abs_zero]; exact hB_nn
    calc
      ∑ k_b ∈ Finset.range (Nat.log 2 B_hi + 1), _
        ≤ ∑ _k_b ∈ Finset.range (Nat.log 2 B_hi + 1), B_term := Finset.sum_le_sum hkb_bd
      _ = ((Nat.log 2 B_hi + 1 : ℕ) : ℝ) * B_term := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hlog_A : ((Nat.log 2 A_hi + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hAhi_X)
  have hlog_B : ((Nat.log 2 B_hi + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hBhi_X)
  calc
    ∑ k_a ∈ Finset.range (Nat.log 2 A_hi + 1), _
      ≤ ∑ _k_a ∈ Finset.range (Nat.log 2 A_hi + 1), ((Nat.log 2 B_hi + 1 : ℕ) : ℝ) * B_term :=
          Finset.sum_le_sum hka_bd
    _ = ((Nat.log 2 A_hi + 1 : ℕ) : ℝ) * ((Nat.log 2 B_hi + 1 : ℕ) : ℝ) * B_term := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * B_term := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (mul_le_mul hlog_A hlog_B (Nat.cast_nonneg _)
            (Nat.cast_nonneg _)) hB_nn

private lemma split_div_interval_b (A_bd P₀ P₁ B_cut : ℕ) (c_a w_b F : ℕ → ℝ) :
    (∑ a ∈ Finset.Icc 1 A_bd, c_a a *
        ∑ b ∈ (Finset.Icc 1 P₁).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
          w_b b * F (a * b)) =
      (∑ a ∈ Finset.Icc 1 A_bd, c_a a *
          ∑ b ∈ (Finset.Icc 1 B_cut).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
            w_b b * F (a * b)) +
        (∑ a ∈ Finset.Icc 1 A_bd, c_a a *
          ∑ b ∈ Finset.Ioc (max B_cut (P₀ / a)) (P₁ / a),
            w_b b * F (a * b)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 P₁).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁))
    (· ≤ B_cut)]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext b; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hb1, _⟩, hP⟩, hb_le⟩; exact ⟨⟨hb1, hb_le⟩, hP⟩
    · rintro ⟨⟨hb1, hb_le⟩, hP⟩
      have hbP1 : b ≤ P₁ := (Nat.le_mul_of_pos_left b ha1).trans hP.2
      exact ⟨⟨⟨hb1, hbP1⟩, hP⟩, hb_le⟩
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext b; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    have hdiv_lt : P₀ / a < b ↔ P₀ < a * b := by
      rw [Nat.div_lt_iff_lt_mul ha1, mul_comm]
    have hdiv_le : b ≤ P₁ / a ↔ a * b ≤ P₁ := by
      rw [Nat.le_div_iff_mul_le ha1, mul_comm]
    constructor
    · rintro ⟨⟨⟨_, _⟩, hP⟩, hgt⟩
      exact ⟨max_lt (Nat.lt_of_not_le hgt) (hdiv_lt.mpr hP.1), hdiv_le.mpr hP.2⟩
    · rintro ⟨hmax, hb_le⟩
      have hb_gt : B_cut < b := (max_lt_iff.mp hmax).1
      have hP_lo : P₀ < a * b := hdiv_lt.mp (max_lt_iff.mp hmax).2
      have hP_hi : a * b ≤ P₁ := hdiv_le.mp hb_le
      have hb1 : 1 ≤ b := by omega
      have hbP1 : b ≤ P₁ := (Nat.le_mul_of_pos_left b ha1).trans hP_hi
      exact ⟨⟨⟨hb1, hbP1⟩, hP_lo, hP_hi⟩, not_le.mpr hb_gt⟩

private lemma vaughan_typeII_dyadic_bound
    {X₀_cr : ℕ} {C_cr : ℝ}
    (hcross : ∀ (X : ℕ), X₀_cr ≤ X →
      ∀ (P P' A₁ A₂ B₁ B₂ D₁ D₂ : ℕ) (f_a f_b g₁ g₂ : ℕ → ℝ) (C_w : ℝ),
        1 ≤ P → P < P' → P' ≤ 2 * P →
        1 ≤ A₁ → A₁ ≤ A₂ → A₂ ≤ 2 * A₁ →
        1 ≤ B₁ → B₁ ≤ B₂ → B₂ ≤ 2 * B₁ →
        1 ≤ D₁ → 1 ≤ D₂ →
        (P : ℝ) / 4 ≤ (A₁ : ℝ) * (B₁ : ℝ) →
        (A₂ : ℝ) * (B₂ : ℝ) ≤ 4 * (P' : ℝ) →
        (B₂ : ℝ) * (2 * (D₁ : ℝ)) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) →
        (A₂ : ℝ) * (2 * (D₂ : ℝ)) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) →
        (A₁ : ℝ) * (B₁ : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ) →
        0 ≤ C_w →
        (∀ a ∈ Finset.Ico A₁ A₂, |f_a a| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ b ∈ Finset.Ico B₁ B₂, |f_b b| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ d₁ ∈ Finset.Ico D₁ (2 * D₁), |g₁ d₁| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ d₂ ∈ Finset.Ico D₂ (2 * D₂), |g₂ d₂| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
        |∑ a ∈ Finset.Ico A₁ A₂,
            ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P < a * b ∧ a * b ≤ P'),
              ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
                f_a a * f_b b * g₁ d₁ * g₂ d₂ *
                  ((((Finset.Ioc X (X + H)).filter (fun k ↦ a * b * d₁ * d₂ ∣ k)).card : ℝ) -
                    (H : ℝ) / ((a * b * d₁ * d₂ : ℕ) : ℝ))| ≤
          C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ))
    (hCcr_nn : 0 ≤ C_cr)
    {η c_z : ℝ} (hη : 0 < η) (hcz : 0 < c_z)
    {C_w C_div5 : ℝ} (hCw1 : 1 ≤ C_w) (hCdiv5 : 0 ≤ C_div5)
    (hdiv_4 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_w * (k : ℝ) ^ (1 / 4000 : ℝ))
    (hdiv_5 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div5 * (k : ℝ) ^ (c_z / 12 : ℝ))
    {C_box X P₀ P₁ : ℕ} {D_P : ℝ}
    (hX_cr : X₀_cr ≤ X) (hX10 : 10 ≤ X)
    (hz₀ : 2 ≤ ⌊(X : ℝ) ^ c_z⌋₊)
    (hz : ⌊(X : ℝ) ^ c_z⌋₊ ≤ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊)
    (hDlo1 : 1 ≤ ⌊(X : ℝ) ^ (5 / 10000 : ℝ)⌋₊)
    (hP0 : 1 ≤ P₀) (hP01 : P₀ < P₁) (hP1_2 : P₁ ≤ 2 * P₀)
    (hP0_z : ⌊(X : ℝ) ^ (95 / 1000 : ℝ)⌋₊ ≤ P₀)
    (hP1_y : (P₁ : ℝ) ≤ ((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (100 / 137 : ℝ))
    (hDP1 : 1 ≤ D_P) (hz₀_DP : (⌊(X : ℝ) ^ c_z⌋₊ : ℝ) ≤ D_P)
    (hDP_le_Dhi : D_P ≤ (X : ℝ) ^ (585 / 1000 : ℝ))
    (hDP_P1 : D_P * (P₁ : ℝ) ≤ (X : ℝ) ^ (585 / 1000 : ℝ))
    (hU1 : 1 ≤ ⌊(X : ℝ) ^ (95 / 1000 : ℝ)⌋₊)
    (hU_sqrt_hi : 2 * (X : ℝ) ^ (42701 / 100000 / 2 : ℝ) ≤ 4 * (X : ℝ) ^ (21355 / 100000 : ℝ))
    (hU_div_hi : 2 * ((X : ℝ) ^ (42701 / 100000 : ℝ) / (X : ℝ) ^ (95 / 1000 : ℝ)) ≤ 2 * (X : ℝ) ^ (372 / 1000 : ℝ))
    (hB2_ev : 4 * (X : ℝ) ^ (3725 / 10000 : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ))
    (hA2_ev1 : 8 * (X : ℝ) ^ (21355 / 100000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hA2_ev2 : 16 * (X : ℝ) ^ (2105 / 10000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hAB_ev : 4 * (X : ℝ) ^ (5855 / 10000 : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ))
    (hlog_4000 : 1 + Real.log (X : ℝ) ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hCbox : (expBoxCount ⌊(X : ℝ) ^ c_z⌋₊ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ η + 2) ^
      (Nat.floor (Real.log ((X : ℝ) ^ (585 / 1000 : ℝ)) / Real.log (⌊(X : ℝ) ^ c_z⌋₊ : ℝ)) + 1) ≤ C_box) :
    let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
    let A : Finset ℕ := Finset.Ioc X (X + H)
    let D_lo : ℝ := (X : ℝ) ^ (5 / 10000 : ℝ)
    let D_hi : ℝ := (X : ℝ) ^ (585 / 1000 : ℝ)
    let z₀ : ℕ := ⌊(X : ℝ) ^ c_z⌋₊
    let z : ℕ := ⌊D_hi ^ (1 / 4 : ℝ)⌋₊
    let E : ℕ → ℝ := expBoxUpper z₀ z η
    let U : ℕ := ⌊(X : ℝ) ^ (95 / 1000 : ℝ)⌋₊
    let W_ab : ℝ := max 1 C_div5 * (X : ℝ) ^ (c_z / 12 : ℝ) * (1 + Real.log (X : ℝ))
    let B_cross : ℝ := ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * ((C_box : ℝ) *
      (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
        (W_ab * (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
          W_ab * (1 + Real.log (X : ℝ)) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ)))))
    |∑ k_a ∈ Finset.range (Nat.log 2 P₁ + 1),
        ∑ k_b ∈ Finset.range (Nat.log 2 P₁ + 1),
          ∑ a ∈ (Finset.Ico (2 ^ k_a) (min (2 * 2 ^ k_a) (P₁ + 1))).filter (U + 1 ≤ ·),
            ∑ b ∈ ((Finset.Ico (2 ^ k_b) (min (2 * 2 ^ k_b) (P₁ + 1))).filter (U + 1 ≤ ·)).filter
                (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
              vaughanTypeIICoeff U a * ArithmeticFunction.vonMangoldt b *
                ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                  (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                    ((((A.filter (fun m ↦ a * b * d_lo * d_hi ∣ m)).card : ℝ) -
                      (H : ℝ) / ((a * b * d_lo * d_hi : ℕ) : ℝ)))| ≤
      2 * B_cross := by
  intro H A D_lo D_hi z₀ z E U W_ab B_cross
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  set V : ℕ := U
  set Δ : ℕ → ℝ := fun m ↦ ((A.filter (fun n ↦ m ∣ n)).card : ℝ) - (H : ℝ) / (m : ℝ)
  set F : ℕ → ℝ := fun k ↦ ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
    (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) * Δ (k * d_lo * d_hi)
  have hWab_nn : 0 ≤ W_ab :=
    mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
      (Real.rpow_nonneg hX_pos.le _)) (add_nonneg zero_le_one (Real.log_nonneg hX_ge1))
  have hP1_le_rpow : (P₁ : ℝ) ≤ (X : ℝ) ^ (42701 / 100000 : ℝ) := by
    have hy_rpow : ((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (100 / 137 : ℝ) =
        (X : ℝ) ^ ((585 / 1000 : ℝ) * (100 / 137 : ℝ)) := by
      rw [← Real.rpow_mul hX_pos.le]
    exact hP1_y.trans (hy_rpow ▸ Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
  have hP1_le_X : P₁ ≤ X := by
    have h1 : (P₁ : ℝ) ≤ (X : ℝ) := hP1_le_rpow.trans (by
      calc (X : ℝ) ^ (42701 / 100000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _)
    exact_mod_cast h1
  have hII_coeff : ∀ a : ℕ, |vaughanTypeIICoeff U a| ≤ (a.divisors.card : ℝ) := by
    intro a
    dsimp [vaughanTypeIICoeff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ d ∈ a.divisors.filter (· ≤ U), |(ArithmeticFunction.moebius d : ℝ)|
        ≤ ∑ _d ∈ a.divisors.filter (· ≤ U), (1 : ℝ) := Finset.sum_le_sum fun d _ ↦ by
            rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      _ = ((a.divisors.filter (· ≤ U)).card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (a.divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hU_P1 : U + 1 ≤ P₁ := by omega
  have hV_P1 : V + 1 ≤ P₁ := by dsimp [V]; omega
  have hsplit_ka :
      (∑ k_a ∈ Finset.range (Nat.log 2 P₁ + 1),
          ∑ k_b ∈ Finset.range (Nat.log 2 P₁ + 1),
            ∑ a ∈ (Finset.Ico (2 ^ k_a) (min (2 * 2 ^ k_a) (P₁ + 1))).filter (U + 1 ≤ ·),
              ∑ b ∈ ((Finset.Ico (2 ^ k_b) (min (2 * 2 ^ k_b) (P₁ + 1))).filter (V + 1 ≤ ·)).filter
                  (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                vaughanTypeIICoeff U a * ArithmeticFunction.vonMangoldt b * F (a * b)) =
        (∑ k_a ∈ Finset.range (Nat.log 2 P₁ + 1),
            ∑ k_b ∈ Finset.range (Nat.log 2 P₁ + 1),
              if k_a ≤ k_b then
                ∑ a ∈ (Finset.Ico (2 ^ k_a) (min (2 * 2 ^ k_a) (P₁ + 1))).filter (U + 1 ≤ ·),
                  ∑ b ∈ ((Finset.Ico (2 ^ k_b) (min (2 * 2 ^ k_b) (P₁ + 1))).filter (V + 1 ≤ ·)).filter
                      (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                    vaughanTypeIICoeff U a * ArithmeticFunction.vonMangoldt b * F (a * b)
              else 0) +
          (∑ k_b ∈ Finset.range (Nat.log 2 P₁ + 1),
            ∑ k_a ∈ Finset.range (Nat.log 2 P₁ + 1),
              if k_b < k_a then
                ∑ b ∈ (Finset.Ico (2 ^ k_b) (min (2 * 2 ^ k_b) (P₁ + 1))).filter (V + 1 ≤ ·),
                  ∑ a ∈ ((Finset.Ico (2 ^ k_a) (min (2 * 2 ^ k_a) (P₁ + 1))).filter (U + 1 ≤ ·)).filter
                      (fun a ↦ P₀ < b * a ∧ b * a ≤ P₁),
                    ArithmeticFunction.vonMangoldt b * vaughanTypeIICoeff U a * F (b * a)
              else 0) := by
    have h1 :
        (∑ k_a ∈ Finset.range (Nat.log 2 P₁ + 1),
            ∑ k_b ∈ Finset.range (Nat.log 2 P₁ + 1),
              ∑ a ∈ (Finset.Ico (2 ^ k_a) (min (2 * 2 ^ k_a) (P₁ + 1))).filter (U + 1 ≤ ·),
                ∑ b ∈ ((Finset.Ico (2 ^ k_b) (min (2 * 2 ^ k_b) (P₁ + 1))).filter (V + 1 ≤ ·)).filter
                    (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                  vaughanTypeIICoeff U a * ArithmeticFunction.vonMangoldt b * F (a * b)) =
          (∑ k_a ∈ Finset.range (Nat.log 2 P₁ + 1),
              ∑ k_b ∈ Finset.range (Nat.log 2 P₁ + 1),
                if k_a ≤ k_b then
                  ∑ a ∈ (Finset.Ico (2 ^ k_a) (min (2 * 2 ^ k_a) (P₁ + 1))).filter (U + 1 ≤ ·),
                    ∑ b ∈ ((Finset.Ico (2 ^ k_b) (min (2 * 2 ^ k_b) (P₁ + 1))).filter (V + 1 ≤ ·)).filter
                        (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                      vaughanTypeIICoeff U a * ArithmeticFunction.vonMangoldt b * F (a * b)
                else 0) +
            (∑ k_a ∈ Finset.range (Nat.log 2 P₁ + 1),
              ∑ k_b ∈ Finset.range (Nat.log 2 P₁ + 1),
                if k_b < k_a then
                  ∑ a ∈ (Finset.Ico (2 ^ k_a) (min (2 * 2 ^ k_a) (P₁ + 1))).filter (U + 1 ≤ ·),
                    ∑ b ∈ ((Finset.Ico (2 ^ k_b) (min (2 * 2 ^ k_b) (P₁ + 1))).filter (V + 1 ≤ ·)).filter
                        (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                      vaughanTypeIICoeff U a * ArithmeticFunction.vonMangoldt b * F (a * b)
                else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k_a _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k_b _ ↦ ?_
      by_cases hle : k_a ≤ k_b
      · have hnot : ¬ k_b < k_a := by omega
        rw [ite_eq_left hle, ite_eq_right hnot, add_zero]
      · have hlt : k_b < k_a := by omega
        rw [ite_eq_right hle, ite_eq_left hlt, zero_add]
    rw [h1]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k_b _ ↦ Finset.sum_congr rfl fun k_a _ ↦ ?_
    split_ifs with hlt
    · have hswap_ab :
          (∑ a ∈ (Finset.Ico (2 ^ k_a) (min (2 * 2 ^ k_a) (P₁ + 1))).filter (U + 1 ≤ ·),
              ∑ b ∈ ((Finset.Ico (2 ^ k_b) (min (2 * 2 ^ k_b) (P₁ + 1))).filter (V + 1 ≤ ·)).filter
                  (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                vaughanTypeIICoeff U a * ArithmeticFunction.vonMangoldt b * F (a * b)) =
            ∑ a ∈ (Finset.Ico (2 ^ k_a) (min (2 * 2 ^ k_a) (P₁ + 1))).filter (U + 1 ≤ ·),
              ∑ b ∈ (Finset.Ico (2 ^ k_b) (min (2 * 2 ^ k_b) (P₁ + 1))).filter (V + 1 ≤ ·),
                if P₀ < a * b ∧ a * b ≤ P₁ then
                  vaughanTypeIICoeff U a * ArithmeticFunction.vonMangoldt b * F (a * b)
                else 0 := by
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
      have hswap_ba :
          (∑ b ∈ (Finset.Ico (2 ^ k_b) (min (2 * 2 ^ k_b) (P₁ + 1))).filter (V + 1 ≤ ·),
              ∑ a ∈ ((Finset.Ico (2 ^ k_a) (min (2 * 2 ^ k_a) (P₁ + 1))).filter (U + 1 ≤ ·)).filter
                  (fun a ↦ P₀ < b * a ∧ b * a ≤ P₁),
                ArithmeticFunction.vonMangoldt b * vaughanTypeIICoeff U a * F (b * a)) =
            ∑ b ∈ (Finset.Ico (2 ^ k_b) (min (2 * 2 ^ k_b) (P₁ + 1))).filter (V + 1 ≤ ·),
              ∑ a ∈ (Finset.Ico (2 ^ k_a) (min (2 * 2 ^ k_a) (P₁ + 1))).filter (U + 1 ≤ ·),
                if P₀ < a * b ∧ a * b ≤ P₁ then
                  vaughanTypeIICoeff U a * ArithmeticFunction.vonMangoldt b * F (a * b)
                else 0 := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [mul_comm b a]
        split_ifs
        · ring
        · rfl
      rw [hswap_ab, hswap_ba, Finset.sum_comm]
    · rfl
  rw [hsplit_ka]
  refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (by ring_nf; exact le_rfl))
  · refine bound_cross_vaughan_dyadic_sum hcross hCcr_nn hη hcz hCw1 hCdiv5 hdiv_4 hdiv_5
      hX_cr hX10 hz₀ hz hDlo1 hP0 hP01 hP1_2 hDP1 hz₀_DP hDP_le_Dhi hDP_P1
      (by omega) hU_P1 hP1_le_X (by omega) hV_P1 hP1_le_X
      hB2_ev hA2_ev1 hA2_ev2 hAB_ev hCbox (· ≤ ·)
      (fun k_a k_b _ _ hle ⟨a, ha, b, hb, ha_lo, hb_lo, _, hP_hi⟩ ↦ by
        have ha_i := Finset.mem_Ico.mp ha
        have hb_i := Finset.mem_Ico.mp hb
        have h2a_sq : (2 ^ k_a : ℝ) ^ 2 ≤ (X : ℝ) ^ (42701 / 100000 : ℝ) := by
          have hpow : 2 ^ k_a ≤ 2 ^ k_b := Nat.pow_le_pow_right (by norm_num) hle
          have h1 : (2 ^ k_a) * (2 ^ k_a) ≤ P₁ :=
            (Nat.mul_le_mul_left (2 ^ k_a) hpow).trans ((Nat.mul_le_mul ha_i.1 hb_i.1).trans hP_hi)
          calc (2 ^ k_a : ℝ) ^ 2 = ((2 ^ k_a * 2 ^ k_a : ℕ) : ℝ) := by push_cast; ring
            _ ≤ (P₁ : ℝ) := by exact_mod_cast h1
            _ ≤ (X : ℝ) ^ (42701 / 100000 : ℝ) := hP1_le_rpow
        have h2a_le : (2 ^ k_a : ℝ) ≤ (X : ℝ) ^ (42701 / 100000 / 2 : ℝ) := by
          have h1 : ((2 ^ k_a : ℝ) ^ 2) ^ (1 / 2 : ℝ) ≤ ((X : ℝ) ^ (42701 / 100000 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (sq_nonneg _) h2a_sq (by norm_num)
          have hL : ((2 ^ k_a : ℝ) ^ 2) ^ (1 / 2 : ℝ) = (2 ^ k_a : ℝ) := by
            rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
          have hR : ((X : ℝ) ^ (42701 / 100000 : ℝ)) ^ (1 / 2 : ℝ) =
              (X : ℝ) ^ (42701 / 100000 / 2 : ℝ) := by
            rw [← Real.rpow_mul hX_pos.le]; congr 1; norm_num
          linarith only [h1, hL, hR]
        have hA2_res : (min (2 * 2 ^ k_a) (P₁ + 1) : ℝ) ≤ 4 * (X : ℝ) ^ (21355 / 100000 : ℝ) := by
          have h1 : (min (2 * 2 ^ k_a) (P₁ + 1) : ℝ) ≤ 2 * (2 ^ k_a : ℝ) := by
            exact_mod_cast min_le_left (2 * 2 ^ k_a) (P₁ + 1)
          exact h1.trans ((mul_le_mul_of_nonneg_left h2a_le (by norm_num)).trans hU_sqrt_hi)
        have h2b_le : (2 ^ k_b : ℝ) ≤ (X : ℝ) ^ (42701 / 100000 : ℝ) / (X : ℝ) ^ (95 / 1000 : ℝ) := by
          have hUa : (X : ℝ) ^ (95 / 1000 : ℝ) < (a : ℝ) := by
            have hlt : (X : ℝ) ^ (95 / 1000 : ℝ) < (U : ℝ) + 1 := Nat.lt_floor_add_one _
            have hle : (U : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast ha_lo
            linarith only [hlt, hle]
          have hba_le : (2 ^ k_b : ℝ) * (a : ℝ) ≤ (P₁ : ℝ) := by
            exact_mod_cast (show 2 ^ k_b * a ≤ P₁ by
              calc 2 ^ k_b * a = a * 2 ^ k_b := by ring
                _ ≤ a * b := Nat.mul_le_mul_left a hb_i.1
                _ ≤ P₁ := hP_hi)
          have hba_le2 : (2 ^ k_b : ℝ) * (X : ℝ) ^ (95 / 1000 : ℝ) ≤ (X : ℝ) ^ (42701 / 100000 : ℝ) := by
            have h1 : (2 ^ k_b : ℝ) * (X : ℝ) ^ (95 / 1000 : ℝ) ≤ (2 ^ k_b : ℝ) * (a : ℝ) :=
              mul_le_mul_of_nonneg_left hUa.le (by positivity)
            exact h1.trans (hba_le.trans hP1_le_rpow)
          exact (le_div_iff₀ (Real.rpow_pos_of_pos hX_pos _)).mpr hba_le2
        have hB2_res : (min (2 * 2 ^ k_b) (P₁ + 1) : ℝ) ≤ 2 * (X : ℝ) ^ (372 / 1000 : ℝ) := by
          have h1 : (min (2 * 2 ^ k_b) (P₁ + 1) : ℝ) ≤ 2 * (2 ^ k_b : ℝ) := by
            exact_mod_cast min_le_left (2 * 2 ^ k_b) (P₁ + 1)
          exact h1.trans ((mul_le_mul_of_nonneg_left h2b_le (by norm_num)).trans hU_div_hi)
        exact ⟨hA2_res, hB2_res⟩)
      (vaughanTypeIICoeff U) ArithmeticFunction.vonMangoldt W_ab hWab_nn
      (fun a ha ↦ by
        have ha_i := Finset.mem_Icc.mp ha
        have ha1 : 1 ≤ a := by omega
        have ha_X : (a : ℝ) ≤ (X : ℝ) := by exact_mod_cast ha_i.2.trans hP1_le_X
        exact (hII_coeff a).trans ((hdiv_4 a ha1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) ha_X (by norm_num)) (zero_le_one.trans hCw1))))
      (fun b hb ↦ by
        have hb_i := Finset.mem_Icc.mp hb
        have hb1 : 1 ≤ b := by omega
        have h1 : |ArithmeticFunction.vonMangoldt b| ≤ Real.log (b : ℝ) := by
          rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact ArithmeticFunction.vonMangoldt_le_log
        have h2 : Real.log (b : ℝ) ≤ 1 + Real.log (X : ℝ) := by
          have hlogb : Real.log (b : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (by exact_mod_cast hb1) (by exact_mod_cast hb_i.2.trans hP1_le_X)
          linarith only [hlogb]
        exact h1.trans (h2.trans hlog_4000))
      (fun a ha b hb ↦ by
        have ha_i := Finset.mem_Icc.mp ha
        have hb_i := Finset.mem_Icc.mp hb
        have ha1 : 1 ≤ a := by omega
        have hb1 : 1 ≤ b := by omega
        have ha_X : (a : ℝ) ≤ (X : ℝ) := by exact_mod_cast ha_i.2.trans hP1_le_X
        have ha_bd : |vaughanTypeIICoeff U a| ≤ max 1 C_div5 * (X : ℝ) ^ (c_z / 12 : ℝ) := by
          refine (hII_coeff a).trans ((hdiv_5 a ha1).trans ?_)
          exact mul_le_mul (le_max_right _ _)
            (Real.rpow_le_rpow (Nat.cast_nonneg _) ha_X (div_nonneg hcz.le (by norm_num)))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _) (le_trans zero_le_one (le_max_left _ _))
        have hb_bd : |ArithmeticFunction.vonMangoldt b| ≤ 1 + Real.log (X : ℝ) := by
          rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hvm := ArithmeticFunction.vonMangoldt_le_log (n := b)
          have hlogb : Real.log (b : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (by exact_mod_cast hb1) (by exact_mod_cast hb_i.2.trans hP1_le_X)
          linarith only [hvm, hlogb]
        rw [abs_mul]
        exact mul_le_mul ha_bd hb_bd (abs_nonneg _)
          (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg hX_pos.le _)))
  · refine bound_cross_vaughan_dyadic_sum hcross hCcr_nn hη hcz hCw1 hCdiv5 hdiv_4 hdiv_5
      hX_cr hX10 hz₀ hz hDlo1 hP0 hP01 hP1_2 hDP1 hz₀_DP hDP_le_Dhi hDP_P1
      (by omega) hV_P1 hP1_le_X (by omega) hU_P1 hP1_le_X
      hB2_ev hA2_ev1 hA2_ev2 hAB_ev hCbox (· < ·)
      (fun k_b k_a _ _ hlt ⟨b, hb, a, ha, hb_lo, ha_lo, _, hP_hi⟩ ↦ by
        have hb_i := Finset.mem_Ico.mp hb
        have ha_i := Finset.mem_Ico.mp ha
        have h2b_sq : (2 ^ k_b : ℝ) ^ 2 ≤ (X : ℝ) ^ (42701 / 100000 : ℝ) := by
          have hpow : 2 ^ k_b ≤ 2 ^ k_a := Nat.pow_le_pow_right (by norm_num) hlt.le
          have h1 : (2 ^ k_b) * (2 ^ k_b) ≤ P₁ :=
            (Nat.mul_le_mul_left (2 ^ k_b) hpow).trans ((Nat.mul_le_mul hb_i.1 ha_i.1).trans hP_hi)
          calc (2 ^ k_b : ℝ) ^ 2 = ((2 ^ k_b * 2 ^ k_b : ℕ) : ℝ) := by push_cast; ring
            _ ≤ (P₁ : ℝ) := by exact_mod_cast h1
            _ ≤ (X : ℝ) ^ (42701 / 100000 : ℝ) := hP1_le_rpow
        have h2b_le : (2 ^ k_b : ℝ) ≤ (X : ℝ) ^ (42701 / 100000 / 2 : ℝ) := by
          have h1 : ((2 ^ k_b : ℝ) ^ 2) ^ (1 / 2 : ℝ) ≤ ((X : ℝ) ^ (42701 / 100000 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (sq_nonneg _) h2b_sq (by norm_num)
          have hL : ((2 ^ k_b : ℝ) ^ 2) ^ (1 / 2 : ℝ) = (2 ^ k_b : ℝ) := by
            rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
          have hR : ((X : ℝ) ^ (42701 / 100000 : ℝ)) ^ (1 / 2 : ℝ) =
              (X : ℝ) ^ (42701 / 100000 / 2 : ℝ) := by
            rw [← Real.rpow_mul hX_pos.le]; congr 1; norm_num
          linarith only [h1, hL, hR]
        have hA2_res : (min (2 * 2 ^ k_b) (P₁ + 1) : ℝ) ≤ 4 * (X : ℝ) ^ (21355 / 100000 : ℝ) := by
          have h1 : (min (2 * 2 ^ k_b) (P₁ + 1) : ℝ) ≤ 2 * (2 ^ k_b : ℝ) := by
            exact_mod_cast min_le_left (2 * 2 ^ k_b) (P₁ + 1)
          exact h1.trans ((mul_le_mul_of_nonneg_left h2b_le (by norm_num)).trans hU_sqrt_hi)
        have h2a_le : (2 ^ k_a : ℝ) ≤ (X : ℝ) ^ (42701 / 100000 : ℝ) / (X : ℝ) ^ (95 / 1000 : ℝ) := by
          have hVb : (X : ℝ) ^ (95 / 1000 : ℝ) < (b : ℝ) := by
            have hlt' : (X : ℝ) ^ (95 / 1000 : ℝ) < (U : ℝ) + 1 := Nat.lt_floor_add_one _
            have hle : (U : ℝ) + 1 ≤ (b : ℝ) := by dsimp [V] at hb_lo; exact_mod_cast hb_lo
            linarith only [hlt', hle]
          have hab_le : (2 ^ k_a : ℝ) * (b : ℝ) ≤ (P₁ : ℝ) := by
            exact_mod_cast (show 2 ^ k_a * b ≤ P₁ by
              calc 2 ^ k_a * b = b * 2 ^ k_a := by ring
                _ ≤ b * a := Nat.mul_le_mul_left b ha_i.1
                _ ≤ P₁ := hP_hi)
          have hab_le2 : (2 ^ k_a : ℝ) * (X : ℝ) ^ (95 / 1000 : ℝ) ≤ (X : ℝ) ^ (42701 / 100000 : ℝ) := by
            have h1 : (2 ^ k_a : ℝ) * (X : ℝ) ^ (95 / 1000 : ℝ) ≤ (2 ^ k_a : ℝ) * (b : ℝ) :=
              mul_le_mul_of_nonneg_left hVb.le (by positivity)
            exact h1.trans (hab_le.trans hP1_le_rpow)
          exact (le_div_iff₀ (Real.rpow_pos_of_pos hX_pos _)).mpr hab_le2
        have hB2_res : (min (2 * 2 ^ k_a) (P₁ + 1) : ℝ) ≤ 2 * (X : ℝ) ^ (372 / 1000 : ℝ) := by
          have h1 : (min (2 * 2 ^ k_a) (P₁ + 1) : ℝ) ≤ 2 * (2 ^ k_a : ℝ) := by
            exact_mod_cast min_le_left (2 * 2 ^ k_a) (P₁ + 1)
          exact h1.trans ((mul_le_mul_of_nonneg_left h2a_le (by norm_num)).trans hU_div_hi)
        exact ⟨hA2_res, hB2_res⟩)
      ArithmeticFunction.vonMangoldt (vaughanTypeIICoeff U) W_ab hWab_nn
      (fun b hb ↦ by
        have hb_i := Finset.mem_Icc.mp hb
        have hb1 : 1 ≤ b := by omega
        have h1 : |ArithmeticFunction.vonMangoldt b| ≤ Real.log (b : ℝ) := by
          rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact ArithmeticFunction.vonMangoldt_le_log
        have h2 : Real.log (b : ℝ) ≤ 1 + Real.log (X : ℝ) := by
          have hlogb : Real.log (b : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (by exact_mod_cast hb1) (by exact_mod_cast hb_i.2.trans hP1_le_X)
          linarith only [hlogb]
        exact h1.trans (h2.trans hlog_4000))
      (fun a ha ↦ by
        have ha_i := Finset.mem_Icc.mp ha
        have ha1 : 1 ≤ a := by omega
        have ha_X : (a : ℝ) ≤ (X : ℝ) := by exact_mod_cast ha_i.2.trans hP1_le_X
        exact (hII_coeff a).trans ((hdiv_4 a ha1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) ha_X (by norm_num)) (zero_le_one.trans hCw1))))
      (fun b hb a ha ↦ by
        have ha_i := Finset.mem_Icc.mp ha
        have hb_i := Finset.mem_Icc.mp hb
        have ha1 : 1 ≤ a := by omega
        have hb1 : 1 ≤ b := by omega
        have ha_X : (a : ℝ) ≤ (X : ℝ) := by exact_mod_cast ha_i.2.trans hP1_le_X
        have ha_bd : |vaughanTypeIICoeff U a| ≤ max 1 C_div5 * (X : ℝ) ^ (c_z / 12 : ℝ) := by
          refine (hII_coeff a).trans ((hdiv_5 a ha1).trans ?_)
          exact mul_le_mul (le_max_right _ _)
            (Real.rpow_le_rpow (Nat.cast_nonneg _) ha_X (div_nonneg hcz.le (by norm_num)))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _) (le_trans zero_le_one (le_max_left _ _))
        have hb_bd : |ArithmeticFunction.vonMangoldt b| ≤ 1 + Real.log (X : ℝ) := by
          rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hvm := ArithmeticFunction.vonMangoldt_le_log (n := b)
          have hlogb : Real.log (b : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (by exact_mod_cast hb1) (by exact_mod_cast hb_i.2.trans hP1_le_X)
          linarith only [hvm, hlogb]
        rw [abs_mul]
        exact (mul_le_mul hb_bd ha_bd (abs_nonneg _)
          (add_nonneg zero_le_one (Real.log_nonneg hX_ge1))).trans_eq (by dsimp [W_ab]; ring))

private lemma dyadic_Icc_filter_eq
    (P₀ P₁ : ℕ) (F : ℕ → ℝ)
    (A_lo A_hi B_lo B_hi : ℕ) (hAlo1 : 1 ≤ A_lo) (hAlo_hi : A_lo ≤ A_hi)
    (hBlo1 : 1 ≤ B_lo) (hBlo_hi : B_lo ≤ B_hi) (f_a f_b : ℕ → ℝ) :
    (∑ a ∈ Finset.Icc A_lo A_hi,
        ∑ b ∈ (Finset.Icc B_lo B_hi).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
          f_a a * f_b b * F (a * b)) =
      ∑ k_a ∈ Finset.range (Nat.log 2 A_hi + 1),
        ∑ k_b ∈ Finset.range (Nat.log 2 B_hi + 1),
          ∑ a ∈ (Finset.Ico (2 ^ k_a) (min (2 * 2 ^ k_a) (A_hi + 1))).filter (A_lo ≤ ·),
            ∑ b ∈ ((Finset.Ico (2 ^ k_b) (min (2 * 2 ^ k_b) (B_hi + 1))).filter (B_lo ≤ ·)).filter
                (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
              f_a a * f_b b * F (a * b) := by
  have hAhi1 : 1 ≤ A_hi := hAlo1.trans hAlo_hi
  have hBhi1 : 1 ≤ B_hi := hBlo1.trans hBlo_hi
  have hfilt_ico : ∀ (N Lo k : ℕ),
      (Finset.Icc 1 N).filter (fun m ↦ 2 ^ k ≤ m ∧ m < 2 * 2 ^ k) =
        Finset.Ico (2 ^ k) (min (2 * 2 ^ k) (N + 1)) := fun N _ k ↦ by
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
  have h1 :
      (∑ a ∈ Finset.Icc A_lo A_hi,
          ∑ b ∈ (Finset.Icc B_lo B_hi).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
            f_a a * f_b b * F (a * b)) =
        ∑ a ∈ Finset.Icc 1 A_hi,
          if A_lo ≤ a then
            ∑ b ∈ Finset.Icc 1 B_hi,
              if B_lo ≤ b then
                if P₀ < a * b ∧ a * b ≤ P₁ then f_a a * f_b b * F (a * b) else 0
              else 0
          else 0 := by
    have hAeq : Finset.Icc A_lo A_hi = (Finset.Icc 1 A_hi).filter (A_lo ≤ ·) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have hBeq : Finset.Icc B_lo B_hi = (Finset.Icc 1 B_hi).filter (B_lo ≤ ·) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hAeq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with ha_lo
    · rw [Finset.sum_filter, hBeq, Finset.sum_filter]
    · rfl
  rw [h1]
  rw [sum_subset_Icc_eq_dyadic_blocks hAhi1 (Finset.Icc 1 A_hi) Subset.rfl]
  refine Finset.sum_congr rfl fun k_a _ ↦ ?_
  rw [hfilt_ico A_hi 0 k_a]
  have h2 : ∀ a : ℕ,
      (if A_lo ≤ a then
          ∑ b ∈ Finset.Icc 1 B_hi,
            if B_lo ≤ b then
              if P₀ < a * b ∧ a * b ≤ P₁ then f_a a * f_b b * F (a * b) else 0
            else 0
        else 0) =
        ∑ k_b ∈ Finset.range (Nat.log 2 B_hi + 1),
          if A_lo ≤ a then
            ∑ b ∈ ((Finset.Ico (2 ^ k_b) (min (2 * 2 ^ k_b) (B_hi + 1))).filter (B_lo ≤ ·)).filter
                (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
              f_a a * f_b b * F (a * b)
          else 0 := by
    intro a
    by_cases ha_lo : A_lo ≤ a
    · rw [ite_eq_left ha_lo]
      rw [sum_subset_Icc_eq_dyadic_blocks hBhi1 (Finset.Icc 1 B_hi) Subset.rfl]
      refine Finset.sum_congr rfl fun k_b _ ↦ ?_
      rw [ite_eq_left ha_lo, hfilt_ico B_hi 0 k_b]
      rw [← Finset.sum_filter]
      rw [← Finset.sum_filter]
    · rw [ite_eq_right ha_lo]
      symm
      exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right ha_lo
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k_b _ ↦ ?_
  rw [Finset.sum_filter]

private lemma vaughan_typeI_general_bound
    {X₀_tI X₀_cr : ℕ} {C_tI C_cr : ℝ}
    (htI : ∀ (X : ℕ), X₀_tI ≤ X →
      ∀ (S_n : Finset ℕ) (B₁ B₂ : ℕ → ℕ) (c : ℕ → ℝ) (C_c : ℝ) (useLog : Bool),
        0 ≤ C_c →
        (∀ n ∈ S_n, 1 ≤ n ∧ (n : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ) ∧
          |c n| ≤ C_c * (X : ℝ) ^ (1 / 1000 : ℝ) ∧
          (X : ℝ) ^ (372 / 1000 : ℝ) ≤ (B₁ n : ℝ) ∧ B₁ n ≤ B₂ n ∧ B₂ n ≤ 2 * B₁ n ∧
          (B₂ n : ℝ) ≤ (X : ℝ) ^ (430 / 1000 : ℝ) ∧
          (n : ℝ) * (B₁ n : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
        let w : ℕ → ℝ := fun b ↦ if useLog then Real.log (b : ℝ) else 1
        |∑ n ∈ S_n, c n *
            ∑ b ∈ Finset.Ico (B₁ n) (B₂ n),
              w b *
                ((((Finset.Ioc X (X + H)).filter (fun k ↦ n * b ∣ k)).card : ℝ) -
                  (H : ℝ) / ((n * b : ℕ) : ℝ))| ≤
          C_tI * C_c * (X : ℝ) ^ (498 / 1000 : ℝ))
    (hcross : ∀ (X : ℕ), X₀_cr ≤ X →
      ∀ (P P' A₁ A₂ B₁ B₂ D₁ D₂ : ℕ) (f_a f_b g₁ g₂ : ℕ → ℝ) (C_w : ℝ),
        1 ≤ P → P < P' → P' ≤ 2 * P →
        1 ≤ A₁ → A₁ ≤ A₂ → A₂ ≤ 2 * A₁ →
        1 ≤ B₁ → B₁ ≤ B₂ → B₂ ≤ 2 * B₁ →
        1 ≤ D₁ → 1 ≤ D₂ →
        (P : ℝ) / 4 ≤ (A₁ : ℝ) * (B₁ : ℝ) →
        (A₂ : ℝ) * (B₂ : ℝ) ≤ 4 * (P' : ℝ) →
        (B₂ : ℝ) * (2 * (D₁ : ℝ)) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) →
        (A₂ : ℝ) * (2 * (D₂ : ℝ)) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) →
        (A₁ : ℝ) * (B₁ : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ) →
        0 ≤ C_w →
        (∀ a ∈ Finset.Ico A₁ A₂, |f_a a| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ b ∈ Finset.Ico B₁ B₂, |f_b b| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ d₁ ∈ Finset.Ico D₁ (2 * D₁), |g₁ d₁| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ d₂ ∈ Finset.Ico D₂ (2 * D₂), |g₂ d₂| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
        |∑ a ∈ Finset.Ico A₁ A₂,
            ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P < a * b ∧ a * b ≤ P'),
              ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
                f_a a * f_b b * g₁ d₁ * g₂ d₂ *
                  ((((Finset.Ioc X (X + H)).filter (fun k ↦ a * b * d₁ * d₂ ∣ k)).card : ℝ) -
                    (H : ℝ) / ((a * b * d₁ * d₂ : ℕ) : ℝ))| ≤
          C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ))
    (hCcr_nn : 0 ≤ C_cr)
    {η c_z : ℝ} (hη : 0 < η) (hcz : 0 < c_z)
    {C_div2 C_w C_div5 : ℝ} (hCdiv2 : 0 ≤ C_div2) (hCw1 : 1 ≤ C_w) (hCdiv5 : 0 ≤ C_div5)
    (hdiv2 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div2 * (k : ℝ) ^ (1 / 2000 : ℝ))
    (hdiv_4 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_w * (k : ℝ) ^ (1 / 4000 : ℝ))
    (hdiv_5 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div5 * (k : ℝ) ^ (c_z / 12 : ℝ))
    {C_box X P₀ P₁ A_bd : ℕ} {D_P : ℝ}
    (hX_tI : X₀_tI ≤ X) (hX_cr : X₀_cr ≤ X) (hX10 : 10 ≤ X)
    (hz₀ : 2 ≤ ⌊(X : ℝ) ^ c_z⌋₊)
    (hz : ⌊(X : ℝ) ^ c_z⌋₊ ≤ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊)
    (hDlo1 : 1 ≤ ⌊(X : ℝ) ^ (5 / 10000 : ℝ)⌋₊)
    (hP0 : 1 ≤ P₀) (hP01 : P₀ < P₁) (hP1_2 : P₁ ≤ 2 * P₀)
    (hDP1 : 1 ≤ D_P) (hz₀_DP : (⌊(X : ℝ) ^ c_z⌋₊ : ℝ) ≤ D_P)
    (hDP_le_Dhi : D_P ≤ (X : ℝ) ^ (585 / 1000 : ℝ))
    (hDP_P1 : D_P * (P₁ : ℝ) ≤ (X : ℝ) ^ (585 / 1000 : ℝ))
    (hP1_hi_tI : (P₁ : ℝ) + 1 ≤ (X : ℝ) ^ (430 / 1000 : ℝ))
    (hDlo_Dhi_X : 2 * (X : ℝ) ^ (5 / 10000 : ℝ) * (X : ℝ) ^ (585 / 1000 : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ))
    (hNmax_X : (X : ℝ) ^ (2135 / 10000 : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ))
    (hB2_ev : 4 * (X : ℝ) ^ (3725 / 10000 : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ))
    (hA2_ev1 : 8 * (X : ℝ) ^ (21355 / 100000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hA2_ev2 : 16 * (X : ℝ) ^ (2105 / 10000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hAB_ev : 4 * (X : ℝ) ^ (5855 / 10000 : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ))
    (hlog_4000 : 1 + Real.log (X : ℝ) ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hCbox : (expBoxCount ⌊(X : ℝ) ^ c_z⌋₊ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ η + 2) ^
      (Nat.floor (Real.log ((X : ℝ) ^ (585 / 1000 : ℝ)) / Real.log (⌊(X : ℝ) ^ c_z⌋₊ : ℝ)) + 1) ≤ C_box)
    (hAbd1 : 1 ≤ A_bd) (hAbd_X : A_bd ≤ X)
    (hAbd_sq : 2 * (A_bd : ℝ) ≤ 4 * (X : ℝ) ^ (21355 / 100000 : ℝ))
    (c_a : ℕ → ℝ) (useLog : Bool)
    (hc_4000 : ∀ a ∈ Finset.Icc 1 A_bd, |c_a a| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hc_2000 : ∀ a ∈ Finset.Icc 1 A_bd, |c_a a| ≤ (1 + 2000 : ℝ) * (X : ℝ) ^ (1 / 2000 : ℝ))
    (hc_W : ∀ a ∈ Finset.Icc 1 A_bd, ∀ b ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (372 / 1000 : ℝ)⌋₊,
      |c_a a * (if useLog then Real.log (b : ℝ) else 1)| ≤
        max 1 C_div5 * (X : ℝ) ^ (c_z / 12 : ℝ) * (1 + Real.log (X : ℝ))) :
    let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
    let A : Finset ℕ := Finset.Ioc X (X + H)
    let D_lo : ℝ := (X : ℝ) ^ (5 / 10000 : ℝ)
    let D_hi : ℝ := (X : ℝ) ^ (585 / 1000 : ℝ)
    let z₀ : ℕ := ⌊(X : ℝ) ^ c_z⌋₊
    let z : ℕ := ⌊D_hi ^ (1 / 4 : ℝ)⌋₊
    let E : ℕ → ℝ := expBoxUpper z₀ z η
    let W_ab : ℝ := max 1 C_div5 * (X : ℝ) ^ (c_z / 12 : ℝ) * (1 + Real.log (X : ℝ))
    let B_cross : ℝ := ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * ((C_box : ℝ) *
      (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
        (W_ab * (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
          W_ab * (1 + Real.log (X : ℝ)) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ)))))
    let Δ : ℕ → ℝ := fun m ↦ ((A.filter (fun n ↦ m ∣ n)).card : ℝ) - (H : ℝ) / (m : ℝ)
    let F : ℕ → ℝ := fun k ↦ ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
      (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) * Δ (k * d_lo * d_hi)
    |∑ k ∈ Finset.Ioc P₀ P₁,
        (∑ ab ∈ k.divisorsAntidiagonal.filter (·.1 ≤ A_bd),
            c_a ab.1 * (if useLog then Real.log (ab.2 : ℝ) else 1)) * F k| ≤
      (C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ)) * C_tI * ((1 + 2000 : ℝ) * C_div2) *
        (X : ℝ) ^ (498 / 1000 : ℝ) + B_cross := by
  intro H A D_lo D_hi z₀ z E W_ab B_cross Δ F
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  set w_b : ℕ → ℝ := fun b ↦ if useLog then Real.log (b : ℝ) else 1
  set S_lo := riUpperSet D_lo z₀
  set S_hi := riBoxRoughUpperSet D_P E z₀ z
  have hSlo_sub : S_lo ⊆ Finset.Icc 1 ⌊D_lo⌋₊ := fun d hd ↦ by
    simp only [S_lo, riUpperSet, Finset.mem_filter] at hd; exact hd.1
  have hShi_sub : S_hi ⊆ Finset.Icc 1 ⌊D_P⌋₊ := fun d hd ↦ by
    simp only [S_hi, riBoxRoughUpperSet, Finset.mem_filter, riBoxUpperSet] at hd
    exact hd.1.1
  have hWab_nn : 0 ≤ W_ab :=
    mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
      (Real.rpow_nonneg hX_pos.le _)) (add_nonneg zero_le_one (Real.log_nonneg hX_ge1))
  set B_cut : ℕ := ⌊(X : ℝ) ^ (372 / 1000 : ℝ)⌋₊
  have hBcut1 : 1 ≤ B_cut := Nat.le_floor (Real.one_le_rpow hX_ge1 (by norm_num))
  have hBcut_le_rpow : (B_cut : ℝ) ≤ (X : ℝ) ^ (372 / 1000 : ℝ) := Nat.floor_le (by positivity)
  have hBcut_le_X : B_cut ≤ X := by
    have h1 : (B_cut : ℝ) ≤ (X : ℝ) := hBcut_le_rpow.trans (by
      calc (X : ℝ) ^ (372 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _)
    exact_mod_cast h1
  have hswap :
      (∑ k ∈ Finset.Ioc P₀ P₁,
          (∑ ab ∈ k.divisorsAntidiagonal.filter (·.1 ≤ A_bd), c_a ab.1 * w_b ab.2) * F k) =
        ∑ a ∈ Finset.Icc 1 A_bd, c_a a *
          ∑ b ∈ (Finset.Icc 1 P₁).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
            w_b b * F (a * b) := by
    have hexp :
        (∑ k ∈ Finset.Ioc P₀ P₁,
            (∑ ab ∈ k.divisorsAntidiagonal.filter (·.1 ≤ A_bd), c_a ab.1 * w_b ab.2) * F k) =
          ∑ k ∈ Finset.Ioc P₀ P₁,
            ∑ ab ∈ k.divisorsAntidiagonal.filter (·.1 ≤ A_bd),
              c_a ab.1 * (w_b ab.2 * F k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ab _ ↦ by ring
    rw [hexp, Finset.sum_sigma']
    have hrhs :
        (∑ a ∈ Finset.Icc 1 A_bd, c_a a *
            ∑ b ∈ (Finset.Icc 1 P₁).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
              w_b b * F (a * b)) =
          ∑ q ∈ (Finset.Icc 1 A_bd ×ˢ Finset.Icc 1 P₁).filter (fun q ↦ P₀ < q.1 * q.2 ∧ q.1 * q.2 ≤ P₁),
            c_a q.1 * (w_b q.2 * F (q.1 * q.2)) := by
      have h1 : ∀ a : ℕ,
          (c_a a *
              ∑ b ∈ (Finset.Icc 1 P₁).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                w_b b * F (a * b)) =
            ∑ b ∈ Finset.Icc 1 P₁,
              if P₀ < a * b ∧ a * b ≤ P₁ then
                c_a a * (w_b b * F (a * b))
              else 0 := fun a ↦ by
        rw [Finset.mul_sum, Finset.sum_filter]
      simp_rw [h1]
      rw [← Finset.sum_product']
      exact (Finset.sum_filter _ _).symm
    rw [hrhs]
    refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      have hp1 := Finset.mem_sigma.mp hp
      have hk := Finset.mem_Ioc.mp hp1.1
      have hab := Finset.mem_filter.mp hp1.2
      have hdiv := Nat.mem_divisorsAntidiagonal.mp hab.1
      have ha1 : 1 ≤ p.2.1 := by
        by_contra h0; have : p.2.1 = 0 := by omega
        rw [this, zero_mul] at hdiv; omega
      have hb1 : 1 ≤ p.2.2 := by
        by_contra h0; have : p.2.2 = 0 := by omega
        rw [this, mul_zero] at hdiv; omega
      have hb_le : p.2.2 ≤ P₁ := by
        have := Nat.le_mul_of_pos_left p.2.2 ha1
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha1, hab.2⟩, Finset.mem_Icc.mpr ⟨hb1, hb_le⟩⟩,
        by rw [hdiv.1]; exact hk.1, by rw [hdiv.1]; exact hk.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp1_div := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).1
      have hp2_div := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).1
      have hk_eq : p₁.1 = p₂.1 := by rw [← hp1_div.1, ← hp2_div.1, heq]
      exact Sigma.ext hk_eq (heq_of_eq heq)
    · intro q hq
      have hqf := Finset.mem_filter.mp hq
      have hqp := Finset.mem_product.mp hqf.1
      have ha := Finset.mem_Icc.mp hqp.1
      have hb := Finset.mem_Icc.mp hqp.2
      refine ⟨⟨q.1 * q.2, q⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr hqf.2,
        Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,
          (Nat.mul_pos ha.1 hb.1).ne'⟩, ha.2⟩⟩, rfl⟩
    · intro p hp
      have hp_div := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1
      rw [hp_div.1]
  have hpull :
      (∑ a ∈ Finset.Icc 1 A_bd, c_a a *
          ∑ b ∈ (Finset.Icc 1 B_cut).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
            w_b b * F (a * b)) =
        ∑ a ∈ Finset.Icc 1 A_bd,
          ∑ b ∈ (Finset.Icc 1 B_cut).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
            c_a a * w_b b * F (a * b) :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hswap, split_div_interval_b A_bd P₀ P₁ B_cut c_a w_b F]
  refine (abs_add_le _ _).trans ((add_comm _ _).le.trans' (add_le_add ?_ ?_))
  · rw [hpull, dyadic_Icc_filter_eq P₀ P₁ F 1 A_bd 1 B_cut le_rfl hAbd1 le_rfl hBcut1]
    have hkeep_tr :
        (∑ k_a ∈ Finset.range (Nat.log 2 A_bd + 1),
            ∑ k_b ∈ Finset.range (Nat.log 2 B_cut + 1),
              ∑ a ∈ (Finset.Ico (2 ^ k_a) (min (2 * 2 ^ k_a) (A_bd + 1))).filter (1 ≤ ·),
                ∑ b ∈ ((Finset.Ico (2 ^ k_b) (min (2 * 2 ^ k_b) (B_cut + 1))).filter (1 ≤ ·)).filter
                    (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                  c_a a * w_b b * F (a * b)) =
          ∑ k_a ∈ Finset.range (Nat.log 2 A_bd + 1),
            ∑ k_b ∈ Finset.range (Nat.log 2 B_cut + 1),
              if (fun _ _ : ℕ ↦ True) k_a k_b then
                ∑ a ∈ (Finset.Ico (2 ^ k_a) (min (2 * 2 ^ k_a) (A_bd + 1))).filter (1 ≤ ·),
                  ∑ b ∈ ((Finset.Ico (2 ^ k_b) (min (2 * 2 ^ k_b) (B_cut + 1))).filter (1 ≤ ·)).filter
                      (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
                    c_a a * w_b b * F (a * b)
              else 0 := by
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (ite_eq_left trivial).symm
    rw [hkeep_tr]
    exact bound_cross_vaughan_dyadic_sum hcross hCcr_nn hη hcz hCw1 hCdiv5 hdiv_4 hdiv_5
      hX_cr hX10 hz₀ hz hDlo1 hP0 hP01 hP1_2 hDP1 hz₀_DP hDP_le_Dhi hDP_P1
      le_rfl hAbd1 hAbd_X le_rfl hBcut1 hBcut_le_X
      hB2_ev hA2_ev1 hA2_ev2 hAB_ev hCbox (fun _ _ ↦ True)
      (fun k_a k_b hka hkb _ _ ↦ ⟨by
        have h1 : (min (2 * 2 ^ k_a) ((A_bd : ℝ) + 1) : ℝ) ≤ 2 * (A_bd : ℝ) := by
          have h2k : 2 ^ k_a ≤ A_bd := Nat.pow_le_of_le_log (by omega)
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hka))
          exact_mod_cast (min_le_left (2 * 2 ^ k_a) (A_bd + 1)).trans (Nat.mul_le_mul_left 2 h2k)
        exact h1.trans hAbd_sq, by
        have h1 : (min (2 * 2 ^ k_b) (B_cut + 1) : ℝ) ≤ 2 * (B_cut : ℝ) := by
          have h2k : 2 ^ k_b ≤ B_cut := Nat.pow_le_of_le_log (by omega)
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkb))
          exact_mod_cast (min_le_left _ _).trans (Nat.mul_le_mul_left 2 h2k)
        exact h1.trans (mul_le_mul_of_nonneg_left hBcut_le_rpow (by norm_num))⟩)
      c_a w_b W_ab hWab_nn hc_4000
      (fun b hb ↦ by
        have hb_i := Finset.mem_Icc.mp hb
        cases useLog
        · dsimp [w_b]; rw [abs_one]
          exact one_le_mul_of_one_le_of_one_le hCw1 (Real.one_le_rpow hX_ge1 (by norm_num))
        · dsimp [w_b]
          have hlog_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast hb_i.1)
          have hlog_le : Real.log (b : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (by exact_mod_cast hb_i.1) (by exact_mod_cast hb_i.2.trans hBcut_le_X)
          rw [abs_of_nonneg hlog_nn]
          exact hlog_le.trans (by linarith only [hlog_4000, Real.log_nonneg hX_ge1]))
      hc_W
  · exact vaughan_high_typeI_block_bound htI hCdiv2 hdiv2 hX_tI hX10
      hP0 hP01 hP1_2 hP1_hi_tI (Real.one_le_rpow hX_ge1 (by norm_num)) hDP1
      ((mul_comm D_P (P₁ : ℝ)).symm ▸ hDP_P1) hDlo_Dhi_X hNmax_X hAbd1 S_lo S_hi hSlo_sub hShi_sub
      c_a (1 + 2000 : ℝ) (by norm_num) hc_2000 useLog

private lemma vaughan_block_II_bound
    {X₀_cr : ℕ} {C_cr : ℝ}
    (hcross : ∀ (X : ℕ), X₀_cr ≤ X →
      ∀ (P P' A₁ A₂ B₁ B₂ D₁ D₂ : ℕ) (f_a f_b g₁ g₂ : ℕ → ℝ) (C_w : ℝ),
        1 ≤ P → P < P' → P' ≤ 2 * P →
        1 ≤ A₁ → A₁ ≤ A₂ → A₂ ≤ 2 * A₁ →
        1 ≤ B₁ → B₁ ≤ B₂ → B₂ ≤ 2 * B₁ →
        1 ≤ D₁ → 1 ≤ D₂ →
        (P : ℝ) / 4 ≤ (A₁ : ℝ) * (B₁ : ℝ) →
        (A₂ : ℝ) * (B₂ : ℝ) ≤ 4 * (P' : ℝ) →
        (B₂ : ℝ) * (2 * (D₁ : ℝ)) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) →
        (A₂ : ℝ) * (2 * (D₂ : ℝ)) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) →
        (A₁ : ℝ) * (B₁ : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ) →
        0 ≤ C_w →
        (∀ a ∈ Finset.Ico A₁ A₂, |f_a a| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ b ∈ Finset.Ico B₁ B₂, |f_b b| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ d₁ ∈ Finset.Ico D₁ (2 * D₁), |g₁ d₁| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ d₂ ∈ Finset.Ico D₂ (2 * D₂), |g₂ d₂| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
        |∑ a ∈ Finset.Ico A₁ A₂,
            ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P < a * b ∧ a * b ≤ P'),
              ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
                f_a a * f_b b * g₁ d₁ * g₂ d₂ *
                  ((((Finset.Ioc X (X + H)).filter (fun k ↦ a * b * d₁ * d₂ ∣ k)).card : ℝ) -
                    (H : ℝ) / ((a * b * d₁ * d₂ : ℕ) : ℝ))| ≤
          C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ))
    (hCcr_nn : 0 ≤ C_cr)
    {η c_z : ℝ} (hη : 0 < η) (hcz : 0 < c_z)
    {C_w C_div5 : ℝ} (hCw1 : 1 ≤ C_w) (hCdiv5 : 0 ≤ C_div5)
    (hdiv_4 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_w * (k : ℝ) ^ (1 / 4000 : ℝ))
    (hdiv_5 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div5 * (k : ℝ) ^ (c_z / 12 : ℝ))
    {C_box X P₀ P₁ : ℕ} {D_P : ℝ}
    (hX_cr : X₀_cr ≤ X) (hX10 : 10 ≤ X)
    (hz₀ : 2 ≤ ⌊(X : ℝ) ^ c_z⌋₊)
    (hz : ⌊(X : ℝ) ^ c_z⌋₊ ≤ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊)
    (hDlo1 : 1 ≤ ⌊(X : ℝ) ^ (5 / 10000 : ℝ)⌋₊)
    (hP0 : 1 ≤ P₀) (hP01 : P₀ < P₁) (hP1_2 : P₁ ≤ 2 * P₀)
    (hP0_z : ⌊(X : ℝ) ^ (95 / 1000 : ℝ)⌋₊ ≤ P₀)
    (hP1_y : (P₁ : ℝ) ≤ ((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (100 / 137 : ℝ))
    (hDP1 : 1 ≤ D_P) (hz₀_DP : (⌊(X : ℝ) ^ c_z⌋₊ : ℝ) ≤ D_P)
    (hDP_le_Dhi : D_P ≤ (X : ℝ) ^ (585 / 1000 : ℝ))
    (hDP_P1 : D_P * (P₁ : ℝ) ≤ (X : ℝ) ^ (585 / 1000 : ℝ))
    (hU1 : 1 ≤ ⌊(X : ℝ) ^ (95 / 1000 : ℝ)⌋₊)
    (hU_sqrt_hi : 2 * (X : ℝ) ^ (42701 / 100000 / 2 : ℝ) ≤ 4 * (X : ℝ) ^ (21355 / 100000 : ℝ))
    (hU_div_hi : 2 * ((X : ℝ) ^ (42701 / 100000 : ℝ) / (X : ℝ) ^ (95 / 1000 : ℝ)) ≤ 2 * (X : ℝ) ^ (372 / 1000 : ℝ))
    (hB2_ev : 4 * (X : ℝ) ^ (3725 / 10000 : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ))
    (hA2_ev1 : 8 * (X : ℝ) ^ (21355 / 100000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hA2_ev2 : 16 * (X : ℝ) ^ (2105 / 10000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hAB_ev : 4 * (X : ℝ) ^ (5855 / 10000 : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ))
    (hlog_4000 : 1 + Real.log (X : ℝ) ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hCbox : (expBoxCount ⌊(X : ℝ) ^ c_z⌋₊ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ η + 2) ^
      (Nat.floor (Real.log ((X : ℝ) ^ (585 / 1000 : ℝ)) / Real.log (⌊(X : ℝ) ^ c_z⌋₊ : ℝ)) + 1) ≤ C_box) :
    let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
    let A : Finset ℕ := Finset.Ioc X (X + H)
    let D_lo : ℝ := (X : ℝ) ^ (5 / 10000 : ℝ)
    let D_hi : ℝ := (X : ℝ) ^ (585 / 1000 : ℝ)
    let z₀ : ℕ := ⌊(X : ℝ) ^ c_z⌋₊
    let z : ℕ := ⌊D_hi ^ (1 / 4 : ℝ)⌋₊
    let E : ℕ → ℝ := expBoxUpper z₀ z η
    let U : ℕ := ⌊(X : ℝ) ^ (95 / 1000 : ℝ)⌋₊
    let W_ab : ℝ := max 1 C_div5 * (X : ℝ) ^ (c_z / 12 : ℝ) * (1 + Real.log (X : ℝ))
    let B_cross : ℝ := ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * ((C_box : ℝ) *
      (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
        (W_ab * (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
          W_ab * (1 + Real.log (X : ℝ)) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ)))))
    |∑ k ∈ Finset.Ioc P₀ P₁,
        (∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ U < mr.1 ∧ U < mr.2),
            vaughanTypeIICoeff U mr.1 * ArithmeticFunction.vonMangoldt mr.2) *
          (∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
              ((((A.filter (fun m ↦ k * d_lo * d_hi ∣ m)).card : ℝ) -
                (H : ℝ) / ((k * d_lo * d_hi : ℕ) : ℝ))))| ≤
      2 * B_cross := by
  intro H A D_lo D_hi z₀ z E U W_ab B_cross
  set Δ : ℕ → ℝ := fun m ↦ ((A.filter (fun n ↦ m ∣ n)).card : ℝ) - (H : ℝ) / (m : ℝ)
  set F : ℕ → ℝ := fun k ↦ ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
    (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) * Δ (k * d_lo * d_hi)
  have hU_P1 : U + 1 ≤ P₁ := by omega
  have hII_swap :
      (∑ k ∈ Finset.Ioc P₀ P₁,
          (∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ U < mr.1 ∧ U < mr.2),
              vaughanTypeIICoeff U mr.1 * ArithmeticFunction.vonMangoldt mr.2) * F k) =
        ∑ a ∈ Finset.Icc (U + 1) P₁,
          ∑ b ∈ (Finset.Icc (U + 1) P₁).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
            vaughanTypeIICoeff U a * ArithmeticFunction.vonMangoldt b * F (a * b) := by
    have hexp :
        (∑ k ∈ Finset.Ioc P₀ P₁,
            (∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ U < mr.1 ∧ U < mr.2),
                vaughanTypeIICoeff U mr.1 * ArithmeticFunction.vonMangoldt mr.2) * F k) =
          ∑ k ∈ Finset.Ioc P₀ P₁,
            ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ U < mr.1 ∧ U < mr.2),
              vaughanTypeIICoeff U mr.1 * ArithmeticFunction.vonMangoldt mr.2 * F k := by
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _
    rw [hexp, Finset.sum_sigma']
    have hrhs :
        (∑ a ∈ Finset.Icc (U + 1) P₁,
            ∑ b ∈ (Finset.Icc (U + 1) P₁).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
              vaughanTypeIICoeff U a * ArithmeticFunction.vonMangoldt b * F (a * b)) =
          ∑ q ∈ (Finset.Icc (U + 1) P₁ ×ˢ Finset.Icc (U + 1) P₁).filter
              (fun q ↦ P₀ < q.1 * q.2 ∧ q.1 * q.2 ≤ P₁),
            vaughanTypeIICoeff U q.1 * ArithmeticFunction.vonMangoldt q.2 * F (q.1 * q.2) := by
      have h1 : ∀ a : ℕ,
          (∑ b ∈ (Finset.Icc (U + 1) P₁).filter (fun b ↦ P₀ < a * b ∧ a * b ≤ P₁),
              vaughanTypeIICoeff U a * ArithmeticFunction.vonMangoldt b * F (a * b)) =
            ∑ b ∈ Finset.Icc (U + 1) P₁,
              if P₀ < a * b ∧ a * b ≤ P₁ then
                vaughanTypeIICoeff U a * ArithmeticFunction.vonMangoldt b * F (a * b)
              else 0 := fun a ↦ Finset.sum_filter _ _
      simp_rw [h1]
      rw [← Finset.sum_product']
      exact (Finset.sum_filter _ _).symm
    rw [hrhs]
    refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      have hp1 := Finset.mem_sigma.mp hp
      have hk := Finset.mem_Ioc.mp hp1.1
      have hab := Finset.mem_filter.mp hp1.2
      have hdiv := Nat.mem_divisorsAntidiagonal.mp hab.1
      have ha_le : p.2.1 ≤ P₁ := by
        have hb1 : 1 ≤ p.2.2 := by
          by_contra h0; have : p.2.2 = 0 := by omega
          rw [this, mul_zero] at hdiv; omega
        have := Nat.le_mul_of_pos_right p.2.1 hb1
        omega
      have hb_le : p.2.2 ≤ P₁ := by
        have ha1 : 1 ≤ p.2.1 := by
          by_contra h0; have : p.2.1 = 0 := by omega
          rw [this, zero_mul] at hdiv; omega
        have := Nat.le_mul_of_pos_left p.2.2 ha1
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hab.2.1, ha_le⟩, Finset.mem_Icc.mpr ⟨hab.2.2, hb_le⟩⟩,
        by rw [hdiv.1]; exact hk.1, by rw [hdiv.1]; exact hk.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp1_div := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).1
      have hp2_div := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).1
      have hk_eq : p₁.1 = p₂.1 := by rw [← hp1_div.1, ← hp2_div.1, heq]
      exact Sigma.ext hk_eq (heq_of_eq heq)
    · intro q hq
      have hqf := Finset.mem_filter.mp hq
      have hqp := Finset.mem_product.mp hqf.1
      have ha := Finset.mem_Icc.mp hqp.1
      have hb := Finset.mem_Icc.mp hqp.2
      refine ⟨⟨q.1 * q.2, q⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr hqf.2,
        Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,
          (Nat.mul_pos (by omega) (by omega)).ne'⟩, ha.1, hb.1⟩⟩, rfl⟩
    · intro p hp
      have hp_div := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1
      rw [hp_div.1]
  rw [hII_swap, dyadic_Icc_filter_eq P₀ P₁ F (U + 1) P₁ (U + 1) P₁ (by omega) hU_P1 (by omega) hU_P1]
  exact vaughan_typeII_dyadic_bound hcross hCcr_nn hη hcz hCw1 hCdiv5 hdiv_4 hdiv_5
    hX_cr hX10 hz₀ hz hDlo1 hP0 hP01 hP1_2 hP0_z hP1_y hDP1 hz₀_DP hDP_le_Dhi hDP_P1
    hU1 hU_sqrt_hi hU_div_hi hB2_ev hA2_ev1 hA2_ev2 hAB_ev hlog_4000 hCbox

private lemma vaughan_block_I1_bound
    {X₀_tI X₀_cr : ℕ} {C_tI C_cr : ℝ}
    (htI : ∀ (X : ℕ), X₀_tI ≤ X →
      ∀ (S_n : Finset ℕ) (B₁ B₂ : ℕ → ℕ) (c : ℕ → ℝ) (C_c : ℝ) (useLog : Bool),
        0 ≤ C_c →
        (∀ n ∈ S_n, 1 ≤ n ∧ (n : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ) ∧
          |c n| ≤ C_c * (X : ℝ) ^ (1 / 1000 : ℝ) ∧
          (X : ℝ) ^ (372 / 1000 : ℝ) ≤ (B₁ n : ℝ) ∧ B₁ n ≤ B₂ n ∧ B₂ n ≤ 2 * B₁ n ∧
          (B₂ n : ℝ) ≤ (X : ℝ) ^ (430 / 1000 : ℝ) ∧
          (n : ℝ) * (B₁ n : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
        let w : ℕ → ℝ := fun b ↦ if useLog then Real.log (b : ℝ) else 1
        |∑ n ∈ S_n, c n *
            ∑ b ∈ Finset.Ico (B₁ n) (B₂ n),
              w b *
                ((((Finset.Ioc X (X + H)).filter (fun k ↦ n * b ∣ k)).card : ℝ) -
                  (H : ℝ) / ((n * b : ℕ) : ℝ))| ≤
          C_tI * C_c * (X : ℝ) ^ (498 / 1000 : ℝ))
    (hcross : ∀ (X : ℕ), X₀_cr ≤ X →
      ∀ (P P' A₁ A₂ B₁ B₂ D₁ D₂ : ℕ) (f_a f_b g₁ g₂ : ℕ → ℝ) (C_w : ℝ),
        1 ≤ P → P < P' → P' ≤ 2 * P →
        1 ≤ A₁ → A₁ ≤ A₂ → A₂ ≤ 2 * A₁ →
        1 ≤ B₁ → B₁ ≤ B₂ → B₂ ≤ 2 * B₁ →
        1 ≤ D₁ → 1 ≤ D₂ →
        (P : ℝ) / 4 ≤ (A₁ : ℝ) * (B₁ : ℝ) →
        (A₂ : ℝ) * (B₂ : ℝ) ≤ 4 * (P' : ℝ) →
        (B₂ : ℝ) * (2 * (D₁ : ℝ)) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) →
        (A₂ : ℝ) * (2 * (D₂ : ℝ)) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) →
        (A₁ : ℝ) * (B₁ : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ) →
        0 ≤ C_w →
        (∀ a ∈ Finset.Ico A₁ A₂, |f_a a| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ b ∈ Finset.Ico B₁ B₂, |f_b b| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ d₁ ∈ Finset.Ico D₁ (2 * D₁), |g₁ d₁| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ d₂ ∈ Finset.Ico D₂ (2 * D₂), |g₂ d₂| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
        |∑ a ∈ Finset.Ico A₁ A₂,
            ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P < a * b ∧ a * b ≤ P'),
              ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
                f_a a * f_b b * g₁ d₁ * g₂ d₂ *
                  ((((Finset.Ioc X (X + H)).filter (fun k ↦ a * b * d₁ * d₂ ∣ k)).card : ℝ) -
                    (H : ℝ) / ((a * b * d₁ * d₂ : ℕ) : ℝ))| ≤
          C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ))
    (hCcr_nn : 0 ≤ C_cr)
    {η c_z : ℝ} (hη : 0 < η) (hcz : 0 < c_z)
    {C_div2 C_w C_div5 : ℝ} (hCdiv2 : 0 ≤ C_div2) (hCw1 : 1 ≤ C_w) (hCdiv5 : 0 ≤ C_div5)
    (hdiv2 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div2 * (k : ℝ) ^ (1 / 2000 : ℝ))
    (hdiv_4 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_w * (k : ℝ) ^ (1 / 4000 : ℝ))
    (hdiv_5 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div5 * (k : ℝ) ^ (c_z / 12 : ℝ))
    {C_box X P₀ P₁ : ℕ} {D_P : ℝ}
    (hX_tI : X₀_tI ≤ X) (hX_cr : X₀_cr ≤ X) (hX10 : 10 ≤ X)
    (hz₀ : 2 ≤ ⌊(X : ℝ) ^ c_z⌋₊)
    (hz : ⌊(X : ℝ) ^ c_z⌋₊ ≤ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊)
    (hDlo1 : 1 ≤ ⌊(X : ℝ) ^ (5 / 10000 : ℝ)⌋₊)
    (hP0 : 1 ≤ P₀) (hP01 : P₀ < P₁) (hP1_2 : P₁ ≤ 2 * P₀)
    (hDP1 : 1 ≤ D_P) (hz₀_DP : (⌊(X : ℝ) ^ c_z⌋₊ : ℝ) ≤ D_P)
    (hDP_le_Dhi : D_P ≤ (X : ℝ) ^ (585 / 1000 : ℝ))
    (hDP_P1 : D_P * (P₁ : ℝ) ≤ (X : ℝ) ^ (585 / 1000 : ℝ))
    (hU1 : 1 ≤ ⌊(X : ℝ) ^ (95 / 1000 : ℝ)⌋₊)
    (hU_sq_hi : 2 * (X : ℝ) ^ (190 / 1000 : ℝ) ≤ 4 * (X : ℝ) ^ (21355 / 100000 : ℝ))
    (hP1_hi_tI : (P₁ : ℝ) + 1 ≤ (X : ℝ) ^ (430 / 1000 : ℝ))
    (hDlo_Dhi_X : 2 * (X : ℝ) ^ (5 / 10000 : ℝ) * (X : ℝ) ^ (585 / 1000 : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ))
    (hNmax_X : (X : ℝ) ^ (2135 / 10000 : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ))
    (hB2_ev : 4 * (X : ℝ) ^ (3725 / 10000 : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ))
    (hA2_ev1 : 8 * (X : ℝ) ^ (21355 / 100000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hA2_ev2 : 16 * (X : ℝ) ^ (2105 / 10000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hAB_ev : 4 * (X : ℝ) ^ (5855 / 10000 : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ))
    (hlog_4000 : 1 + Real.log (X : ℝ) ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hCbox : (expBoxCount ⌊(X : ℝ) ^ c_z⌋₊ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ η + 2) ^
      (Nat.floor (Real.log ((X : ℝ) ^ (585 / 1000 : ℝ)) / Real.log (⌊(X : ℝ) ^ c_z⌋₊ : ℝ)) + 1) ≤ C_box) :
    let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
    let A : Finset ℕ := Finset.Ioc X (X + H)
    let D_lo : ℝ := (X : ℝ) ^ (5 / 10000 : ℝ)
    let D_hi : ℝ := (X : ℝ) ^ (585 / 1000 : ℝ)
    let z₀ : ℕ := ⌊(X : ℝ) ^ c_z⌋₊
    let z : ℕ := ⌊D_hi ^ (1 / 4 : ℝ)⌋₊
    let E : ℕ → ℝ := expBoxUpper z₀ z η
    let U : ℕ := ⌊(X : ℝ) ^ (95 / 1000 : ℝ)⌋₊
    let W_ab : ℝ := max 1 C_div5 * (X : ℝ) ^ (c_z / 12 : ℝ) * (1 + Real.log (X : ℝ))
    let B_cross : ℝ := ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * ((C_box : ℝ) *
      (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
        (W_ab * (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
          W_ab * (1 + Real.log (X : ℝ)) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ)))))
    |∑ k ∈ Finset.Ioc P₀ P₁,
        (∑ ab ∈ k.divisorsAntidiagonal.filter (·.1 ≤ U),
            (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ)) *
          (∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
              ((((A.filter (fun m ↦ k * d_lo * d_hi ∣ m)).card : ℝ) -
                (H : ℝ) / ((k * d_lo * d_hi : ℕ) : ℝ))))| ≤
      (C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ)) * C_tI * ((1 + 2000 : ℝ) * C_div2) *
        (X : ℝ) ^ (498 / 1000 : ℝ) + B_cross := by
  intro H A D_lo D_hi z₀ z E U W_ab B_cross
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hU_le_rpow : (U : ℝ) ≤ (X : ℝ) ^ (95 / 1000 : ℝ) := Nat.floor_le (by positivity)
  have hU_le_X : U ≤ X := by
    have h1 : (U : ℝ) ≤ (X : ℝ) := hU_le_rpow.trans (by
      calc (X : ℝ) ^ (95 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _)
    exact_mod_cast h1
  have hU_sq : 2 * (U : ℝ) ≤ 4 * (X : ℝ) ^ (21355 / 100000 : ℝ) := by
    calc 2 * (U : ℝ) ≤ 2 * (X : ℝ) ^ (95 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hU_le_rpow (by norm_num)
      _ ≤ 2 * (X : ℝ) ^ (190 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)) (by norm_num)
      _ ≤ 4 * (X : ℝ) ^ (21355 / 100000 : ℝ) := hU_sq_hi
  set B_cut : ℕ := ⌊(X : ℝ) ^ (372 / 1000 : ℝ)⌋₊
  have hBcut_le_rpow : (B_cut : ℝ) ≤ (X : ℝ) ^ (372 / 1000 : ℝ) := Nat.floor_le (by positivity)
  have hBcut_le_X : B_cut ≤ X := by
    have h1 : (B_cut : ℝ) ≤ (X : ℝ) := hBcut_le_rpow.trans (by
      calc (X : ℝ) ^ (372 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _)
    exact_mod_cast h1
  exact vaughan_typeI_general_bound htI hcross hCcr_nn hη hcz hCdiv2 hCw1 hCdiv5
    hdiv2 hdiv_4 hdiv_5 hX_tI hX_cr hX10 hz₀ hz hDlo1 hP0 hP01 hP1_2 hDP1 hz₀_DP
    hDP_le_Dhi hDP_P1 hP1_hi_tI hDlo_Dhi_X hNmax_X hB2_ev hA2_ev1 hA2_ev2 hAB_ev hlog_4000 hCbox
    hU1 hU_le_X hU_sq (fun a ↦ (ArithmeticFunction.moebius a : ℝ)) true
    (fun a _ ↦ by
      have hμ : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := a)
      exact hμ.trans (one_le_mul_of_one_le_of_one_le hCw1 (Real.one_le_rpow hX_ge1 (by norm_num))))
    (fun a _ ↦ by
      have hμ : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := a)
      exact hμ.trans (one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_rpow hX_ge1 (by norm_num))))
    (fun a _ b hb ↦ by
      have hb_i := Finset.mem_Icc.mp hb
      have hμ : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := a)
      have hlog_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast hb_i.1)
      have hlogb : Real.log (b : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < b)) (by exact_mod_cast hb_i.2.trans hBcut_le_X)
      have hlog_le : Real.log (b : ℝ) ≤ 1 + Real.log (X : ℝ) := by linarith only [hlogb]
      have h1_c : (1 : ℝ) ≤ max 1 C_div5 * (X : ℝ) ^ (c_z / 12 : ℝ) :=
        one_le_mul_of_one_le_of_one_le (le_max_left _ _)
          (Real.one_le_rpow hX_ge1 (div_nonneg hcz.le (by norm_num)))
      change |(ArithmeticFunction.moebius a : ℝ) * Real.log (b : ℝ)| ≤ _
      rw [abs_mul, abs_of_nonneg hlog_nn]
      calc |(ArithmeticFunction.moebius a : ℝ)| * Real.log (b : ℝ)
        ≤ 1 * (1 + Real.log (X : ℝ)) := mul_le_mul hμ hlog_le hlog_nn zero_le_one
        _ ≤ (max 1 C_div5 * (X : ℝ) ^ (c_z / 12 : ℝ)) * (1 + Real.log (X : ℝ)) :=
              mul_le_mul_of_nonneg_right h1_c (add_nonneg zero_le_one (Real.log_nonneg hX_ge1)))

private lemma vaughan_block_I2_bound
    {X₀_tI X₀_cr : ℕ} {C_tI C_cr : ℝ}
    (htI : ∀ (X : ℕ), X₀_tI ≤ X →
      ∀ (S_n : Finset ℕ) (B₁ B₂ : ℕ → ℕ) (c : ℕ → ℝ) (C_c : ℝ) (useLog : Bool),
        0 ≤ C_c →
        (∀ n ∈ S_n, 1 ≤ n ∧ (n : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ) ∧
          |c n| ≤ C_c * (X : ℝ) ^ (1 / 1000 : ℝ) ∧
          (X : ℝ) ^ (372 / 1000 : ℝ) ≤ (B₁ n : ℝ) ∧ B₁ n ≤ B₂ n ∧ B₂ n ≤ 2 * B₁ n ∧
          (B₂ n : ℝ) ≤ (X : ℝ) ^ (430 / 1000 : ℝ) ∧
          (n : ℝ) * (B₁ n : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
        let w : ℕ → ℝ := fun b ↦ if useLog then Real.log (b : ℝ) else 1
        |∑ n ∈ S_n, c n *
            ∑ b ∈ Finset.Ico (B₁ n) (B₂ n),
              w b *
                ((((Finset.Ioc X (X + H)).filter (fun k ↦ n * b ∣ k)).card : ℝ) -
                  (H : ℝ) / ((n * b : ℕ) : ℝ))| ≤
          C_tI * C_c * (X : ℝ) ^ (498 / 1000 : ℝ))
    (hcross : ∀ (X : ℕ), X₀_cr ≤ X →
      ∀ (P P' A₁ A₂ B₁ B₂ D₁ D₂ : ℕ) (f_a f_b g₁ g₂ : ℕ → ℝ) (C_w : ℝ),
        1 ≤ P → P < P' → P' ≤ 2 * P →
        1 ≤ A₁ → A₁ ≤ A₂ → A₂ ≤ 2 * A₁ →
        1 ≤ B₁ → B₁ ≤ B₂ → B₂ ≤ 2 * B₁ →
        1 ≤ D₁ → 1 ≤ D₂ →
        (P : ℝ) / 4 ≤ (A₁ : ℝ) * (B₁ : ℝ) →
        (A₂ : ℝ) * (B₂ : ℝ) ≤ 4 * (P' : ℝ) →
        (B₂ : ℝ) * (2 * (D₁ : ℝ)) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) →
        (A₂ : ℝ) * (2 * (D₂ : ℝ)) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) →
        (A₁ : ℝ) * (B₁ : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ) →
        0 ≤ C_w →
        (∀ a ∈ Finset.Ico A₁ A₂, |f_a a| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ b ∈ Finset.Ico B₁ B₂, |f_b b| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ d₁ ∈ Finset.Ico D₁ (2 * D₁), |g₁ d₁| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ d₂ ∈ Finset.Ico D₂ (2 * D₂), |g₂ d₂| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
        |∑ a ∈ Finset.Ico A₁ A₂,
            ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P < a * b ∧ a * b ≤ P'),
              ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
                f_a a * f_b b * g₁ d₁ * g₂ d₂ *
                  ((((Finset.Ioc X (X + H)).filter (fun k ↦ a * b * d₁ * d₂ ∣ k)).card : ℝ) -
                    (H : ℝ) / ((a * b * d₁ * d₂ : ℕ) : ℝ))| ≤
          C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ))
    (hCcr_nn : 0 ≤ C_cr)
    {η c_z : ℝ} (hη : 0 < η) (hcz : 0 < c_z)
    {C_div2 C_w C_div5 : ℝ} (hCdiv2 : 0 ≤ C_div2) (hCw1 : 1 ≤ C_w) (hCdiv5 : 0 ≤ C_div5)
    (hdiv2 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div2 * (k : ℝ) ^ (1 / 2000 : ℝ))
    (hdiv_4 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_w * (k : ℝ) ^ (1 / 4000 : ℝ))
    (hdiv_5 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div5 * (k : ℝ) ^ (c_z / 12 : ℝ))
    {C_box X P₀ P₁ : ℕ} {D_P : ℝ}
    (hX_tI : X₀_tI ≤ X) (hX_cr : X₀_cr ≤ X) (hX10 : 10 ≤ X)
    (hz₀ : 2 ≤ ⌊(X : ℝ) ^ c_z⌋₊)
    (hz : ⌊(X : ℝ) ^ c_z⌋₊ ≤ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊)
    (hDlo1 : 1 ≤ ⌊(X : ℝ) ^ (5 / 10000 : ℝ)⌋₊)
    (hP0 : 1 ≤ P₀) (hP01 : P₀ < P₁) (hP1_2 : P₁ ≤ 2 * P₀)
    (hDP1 : 1 ≤ D_P) (hz₀_DP : (⌊(X : ℝ) ^ c_z⌋₊ : ℝ) ≤ D_P)
    (hDP_le_Dhi : D_P ≤ (X : ℝ) ^ (585 / 1000 : ℝ))
    (hDP_P1 : D_P * (P₁ : ℝ) ≤ (X : ℝ) ^ (585 / 1000 : ℝ))
    (hU1 : 1 ≤ ⌊(X : ℝ) ^ (95 / 1000 : ℝ)⌋₊)
    (hU_sq_hi : 2 * (X : ℝ) ^ (190 / 1000 : ℝ) ≤ 4 * (X : ℝ) ^ (21355 / 100000 : ℝ))
    (hP1_hi_tI : (P₁ : ℝ) + 1 ≤ (X : ℝ) ^ (430 / 1000 : ℝ))
    (hDlo_Dhi_X : 2 * (X : ℝ) ^ (5 / 10000 : ℝ) * (X : ℝ) ^ (585 / 1000 : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ))
    (hNmax_X : (X : ℝ) ^ (2135 / 10000 : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ))
    (hB2_ev : 4 * (X : ℝ) ^ (3725 / 10000 : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ))
    (hA2_ev1 : 8 * (X : ℝ) ^ (21355 / 100000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hA2_ev2 : 16 * (X : ℝ) ^ (2105 / 10000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hAB_ev : 4 * (X : ℝ) ^ (5855 / 10000 : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ))
    (hlog_4000 : 1 + Real.log (X : ℝ) ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hlog_2000 : 1 + Real.log (X : ℝ) ≤ (1 + 2000 : ℝ) * (X : ℝ) ^ (1 / 2000 : ℝ))
    (hCbox : (expBoxCount ⌊(X : ℝ) ^ c_z⌋₊ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ η + 2) ^
      (Nat.floor (Real.log ((X : ℝ) ^ (585 / 1000 : ℝ)) / Real.log (⌊(X : ℝ) ^ c_z⌋₊ : ℝ)) + 1) ≤ C_box) :
    let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
    let A : Finset ℕ := Finset.Ioc X (X + H)
    let D_lo : ℝ := (X : ℝ) ^ (5 / 10000 : ℝ)
    let D_hi : ℝ := (X : ℝ) ^ (585 / 1000 : ℝ)
    let z₀ : ℕ := ⌊(X : ℝ) ^ c_z⌋₊
    let z : ℕ := ⌊D_hi ^ (1 / 4 : ℝ)⌋₊
    let E : ℕ → ℝ := expBoxUpper z₀ z η
    let U : ℕ := ⌊(X : ℝ) ^ (95 / 1000 : ℝ)⌋₊
    let W_ab : ℝ := max 1 C_div5 * (X : ℝ) ^ (c_z / 12 : ℝ) * (1 + Real.log (X : ℝ))
    let B_cross : ℝ := ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * ((C_box : ℝ) *
      (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
        (W_ab * (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
          W_ab * (1 + Real.log (X : ℝ)) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ)))))
    |∑ k ∈ Finset.Ioc P₀ P₁,
        (∑ mb ∈ k.divisorsAntidiagonal.filter (·.1 ≤ U * U),
            vaughanTypeIAsymCoeff U U mb.1) *
          (∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
              ((((A.filter (fun m ↦ k * d_lo * d_hi ∣ m)).card : ℝ) -
                (H : ℝ) / ((k * d_lo * d_hi : ℕ) : ℝ))))| ≤
      (C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ)) * C_tI * ((1 + 2000 : ℝ) * C_div2) *
        (X : ℝ) ^ (498 / 1000 : ℝ) + B_cross := by
  intro H A D_lo D_hi z₀ z E U W_ab B_cross
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hU_le_rpow : (U : ℝ) ≤ (X : ℝ) ^ (95 / 1000 : ℝ) := Nat.floor_le (by positivity)
  have hUV_le_rpow : (U * U : ℝ) ≤ (X : ℝ) ^ (190 / 1000 : ℝ) := by
    calc (U : ℝ) * (U : ℝ) ≤ (X : ℝ) ^ (95 / 1000 : ℝ) * (X : ℝ) ^ (95 / 1000 : ℝ) :=
          mul_le_mul hU_le_rpow hU_le_rpow (Nat.cast_nonneg _) (by positivity)
      _ = (X : ℝ) ^ (190 / 1000 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 1; norm_num
  have hUV_le_X : U * U ≤ X := by
    have h1 : ((U * U : ℕ) : ℝ) ≤ (X : ℝ) := by
      push_cast; exact hUV_le_rpow.trans (by
        calc (X : ℝ) ^ (190 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
          _ = (X : ℝ) := Real.rpow_one _)
    exact_mod_cast h1
  have hUV1 : 1 ≤ U * U := Nat.mul_pos hU1 hU1
  have hUV_sq : 2 * ((U * U : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ (21355 / 100000 : ℝ) := by
    calc 2 * ((U * U : ℕ) : ℝ) = 2 * ((U : ℝ) * (U : ℝ)) := by push_cast; rfl
      _ ≤ 2 * (X : ℝ) ^ (190 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hUV_le_rpow (by norm_num)
      _ ≤ 4 * (X : ℝ) ^ (21355 / 100000 : ℝ) := hU_sq_hi
  have hbd := vaughan_typeI_general_bound htI hcross hCcr_nn hη hcz hCdiv2 hCw1 hCdiv5
    hdiv2 hdiv_4 hdiv_5 hX_tI hX_cr hX10 hz₀ hz hDlo1 hP0 hP01 hP1_2 hDP1 hz₀_DP
    hDP_le_Dhi hDP_P1 hP1_hi_tI hDlo_Dhi_X hNmax_X hB2_ev hA2_ev1 hA2_ev2 hAB_ev hlog_4000 hCbox
    hUV1 hUV_le_X hUV_sq (vaughanTypeIAsymCoeff U U) false
    (fun m hm ↦ by
      have hm_i := Finset.mem_Icc.mp hm
      have h1 := abs_vaughanTypeIAsymCoeff_le U U m
      have h2 : Real.log (m : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast hm_i.1) (by exact_mod_cast hm_i.2.trans hUV_le_X)
      exact h1.trans (h2.trans (by linarith only [hlog_4000, Real.log_nonneg hX_ge1])))
    (fun m hm ↦ by
      have hm_i := Finset.mem_Icc.mp hm
      have h1 := abs_vaughanTypeIAsymCoeff_le U U m
      have hlogm : Real.log (m : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast hm_i.1) (by exact_mod_cast hm_i.2.trans hUV_le_X)
      have h2 : Real.log (m : ℝ) ≤ 1 + Real.log (X : ℝ) := by linarith only [hlogm]
      exact h1.trans (h2.trans hlog_2000))
    (fun m hm _ _ ↦ by
      have hm_i := Finset.mem_Icc.mp hm
      have h1 := abs_vaughanTypeIAsymCoeff_le U U m
      have hlogm : Real.log (m : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast hm_i.1) (by exact_mod_cast hm_i.2.trans hUV_le_X)
      have h2 : Real.log (m : ℝ) ≤ 1 + Real.log (X : ℝ) := by linarith only [hlogm]
      have h1_c : (1 : ℝ) ≤ max 1 C_div5 * (X : ℝ) ^ (c_z / 12 : ℝ) :=
        one_le_mul_of_one_le_of_one_le (le_max_left _ _)
          (Real.one_le_rpow hX_ge1 (div_nonneg hcz.le (by norm_num)))
      change |vaughanTypeIAsymCoeff U U m * 1| ≤ _
      rw [mul_one]
      exact h1.trans (h2.trans (le_mul_of_one_le_left (add_nonneg zero_le_one (Real.log_nonneg hX_ge1)) h1_c)))
  have hsum_eq :
      (∑ k ∈ Finset.Ioc P₀ P₁,
          (∑ mb ∈ k.divisorsAntidiagonal.filter (·.1 ≤ U * U),
              vaughanTypeIAsymCoeff U U mb.1) *
            (∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                ((((A.filter (fun m ↦ k * d_lo * d_hi ∣ m)).card : ℝ) -
                  (H : ℝ) / ((k * d_lo * d_hi : ℕ) : ℝ))))) =
        ∑ k ∈ Finset.Ioc P₀ P₁,
          (∑ ab ∈ k.divisorsAntidiagonal.filter (·.1 ≤ U * U),
              vaughanTypeIAsymCoeff U U ab.1 * (if false = true then Real.log (ab.2 : ℝ) else 1)) *
            (∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
              (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                ((((A.filter (fun m ↦ k * d_lo * d_hi ∣ m)).card : ℝ) -
                  (H : ℝ) / ((k * d_lo * d_hi : ℕ) : ℝ)))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun mb _ ↦ ?_
    simp only [Bool.false_eq_true, ite_false, mul_one]
  rw [hsum_eq]
  exact hbd

private lemma richert_triangle_three {S1 S2 S3 T B : ℝ}
    (h1 : |S1| ≤ T + B) (h2 : |S2| ≤ T + B) (h3 : |S3| ≤ 2 * B) :
    |S1 - S2 - S3| ≤ 2 * T + 4 * B := by
  have ha1 := abs_sub (S1 - S2) S3
  have ha2 := abs_sub S1 S2
  linarith

private lemma vaughan_block_decomp {P₀ P₁ U : ℕ} (hU1 : 1 ≤ U) (hP0U : U ≤ P₀)
    (F : ℕ → ℝ) {T B : ℝ}
    (h1 : |∑ k ∈ Finset.Ioc P₀ P₁, (∑ ab ∈ k.divisorsAntidiagonal.filter (·.1 ≤ U),
        (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ)) * F k| ≤ T + B)
    (h2 : |∑ k ∈ Finset.Ioc P₀ P₁, (∑ mb ∈ k.divisorsAntidiagonal.filter (·.1 ≤ U * U),
        vaughanTypeIAsymCoeff U U mb.1) * F k| ≤ T + B)
    (h3 : |∑ k ∈ Finset.Ioc P₀ P₁, (∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ U < mr.1 ∧ U < mr.2),
        vaughanTypeIICoeff U mr.1 * ArithmeticFunction.vonMangoldt mr.2) * F k| ≤ 2 * B) :
    |∑ k ∈ Finset.Ioc P₀ P₁, ArithmeticFunction.vonMangoldt k * F k| ≤ 2 * T + 4 * B := by
  have hvaughan_sum :
      (∑ k ∈ Finset.Ioc P₀ P₁, ArithmeticFunction.vonMangoldt k * F k) =
        (∑ k ∈ Finset.Ioc P₀ P₁,
            (∑ ab ∈ k.divisorsAntidiagonal.filter (·.1 ≤ U),
                (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ)) * F k) -
          (∑ k ∈ Finset.Ioc P₀ P₁,
            (∑ mb ∈ k.divisorsAntidiagonal.filter (·.1 ≤ U * U),
                vaughanTypeIAsymCoeff U U mb.1) * F k) -
          (∑ k ∈ Finset.Ioc P₀ P₁,
            (∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ U < mr.1 ∧ U < mr.2),
                vaughanTypeIICoeff U mr.1 * ArithmeticFunction.vonMangoldt mr.2) * F k) := by
    have hpt : ∀ k ∈ Finset.Ioc P₀ P₁,
        ArithmeticFunction.vonMangoldt k * F k =
          (∑ ab ∈ k.divisorsAntidiagonal.filter (·.1 ≤ U),
              (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ)) * F k -
            (∑ mb ∈ k.divisorsAntidiagonal.filter (·.1 ≤ U * U),
                vaughanTypeIAsymCoeff U U mb.1) * F k -
            (∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ U < mr.1 ∧ U < mr.2),
                vaughanTypeIICoeff U mr.1 * ArithmeticFunction.vonMangoldt mr.2) * F k := by
      intro k hk
      have hk_max : max U U < k := by
        have := (Finset.mem_Ioc.mp hk).1
        have : max U U = U := max_self U
        omega
      rw [vaughan_vonMangoldt_asym_eq hU1 hU1 hk_max]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [hvaughan_sum]
  exact richert_triangle_three h1 h2 h3

/-- **Vaughan block bound (`A2_04b3.2`)**:
For any dyadic sub-interval `Ioc P₀ P₁` inside Case 2 (`P₁ ≤ ⌊y⌋₊`, `P₀ ≥ z - 1`, `D_P * P₁ ≤ D_hi`),
decomposing `ArithmeticFunction.vonMangoldt` at `U = V = ⌊X^{0.095}⌋₊` bounds `|∑ k ∈ Ioc P₀ P₁, Λ k * F k|`
by Type I (`vaughan_high_typeI_block_bound` + `bound_cross_vaughan_dyadic_sum`) plus Type II (`bound_cross_vaughan_dyadic_sum`). -/
private lemma vaughan_block_bound
    {X₀_tI X₀_cr : ℕ} {C_tI C_cr : ℝ}
    (htI : ∀ (X : ℕ), X₀_tI ≤ X →
      ∀ (S_n : Finset ℕ) (B₁ B₂ : ℕ → ℕ) (c : ℕ → ℝ) (C_c : ℝ) (useLog : Bool),
        0 ≤ C_c →
        (∀ n ∈ S_n, 1 ≤ n ∧ (n : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ) ∧
          |c n| ≤ C_c * (X : ℝ) ^ (1 / 1000 : ℝ) ∧
          (X : ℝ) ^ (372 / 1000 : ℝ) ≤ (B₁ n : ℝ) ∧ B₁ n ≤ B₂ n ∧ B₂ n ≤ 2 * B₁ n ∧
          (B₂ n : ℝ) ≤ (X : ℝ) ^ (430 / 1000 : ℝ) ∧
          (n : ℝ) * (B₁ n : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
        let w : ℕ → ℝ := fun b ↦ if useLog then Real.log (b : ℝ) else 1
        |∑ n ∈ S_n, c n *
            ∑ b ∈ Finset.Ico (B₁ n) (B₂ n),
              w b *
                ((((Finset.Ioc X (X + H)).filter (fun k ↦ n * b ∣ k)).card : ℝ) -
                  (H : ℝ) / ((n * b : ℕ) : ℝ))| ≤
          C_tI * C_c * (X : ℝ) ^ (498 / 1000 : ℝ))
    (hcross : ∀ (X : ℕ), X₀_cr ≤ X →
      ∀ (P P' A₁ A₂ B₁ B₂ D₁ D₂ : ℕ) (f_a f_b g₁ g₂ : ℕ → ℝ) (C_w : ℝ),
        1 ≤ P → P < P' → P' ≤ 2 * P →
        1 ≤ A₁ → A₁ ≤ A₂ → A₂ ≤ 2 * A₁ →
        1 ≤ B₁ → B₁ ≤ B₂ → B₂ ≤ 2 * B₁ →
        1 ≤ D₁ → 1 ≤ D₂ →
        (P : ℝ) / 4 ≤ (A₁ : ℝ) * (B₁ : ℝ) →
        (A₂ : ℝ) * (B₂ : ℝ) ≤ 4 * (P' : ℝ) →
        (B₂ : ℝ) * (2 * (D₁ : ℝ)) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) →
        (A₂ : ℝ) * (2 * (D₂ : ℝ)) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) →
        (A₁ : ℝ) * (B₁ : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ) →
        0 ≤ C_w →
        (∀ a ∈ Finset.Ico A₁ A₂, |f_a a| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ b ∈ Finset.Ico B₁ B₂, |f_b b| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ d₁ ∈ Finset.Ico D₁ (2 * D₁), |g₁ d₁| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ d₂ ∈ Finset.Ico D₂ (2 * D₂), |g₂ d₂| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
        |∑ a ∈ Finset.Ico A₁ A₂,
            ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P < a * b ∧ a * b ≤ P'),
              ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
                f_a a * f_b b * g₁ d₁ * g₂ d₂ *
                  ((((Finset.Ioc X (X + H)).filter (fun k ↦ a * b * d₁ * d₂ ∣ k)).card : ℝ) -
                    (H : ℝ) / ((a * b * d₁ * d₂ : ℕ) : ℝ))| ≤
          C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ))
    (hCcr_nn : 0 ≤ C_cr)
    {η c_z : ℝ} (hη : 0 < η) (hcz : 0 < c_z)
    {C_div2 C_w C_div5 : ℝ} (hCdiv2 : 0 ≤ C_div2) (hCw1 : 1 ≤ C_w) (hCdiv5 : 0 ≤ C_div5)
    (hdiv2 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div2 * (k : ℝ) ^ (1 / 2000 : ℝ))
    (hdiv_4 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_w * (k : ℝ) ^ (1 / 4000 : ℝ))
    (hdiv_5 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div5 * (k : ℝ) ^ (c_z / 12 : ℝ))
    {C_box : ℕ}
    {X P₀ P₁ : ℕ} {D_P : ℝ}
    (hX_tI : X₀_tI ≤ X) (hX_cr : X₀_cr ≤ X) (hX10 : 10 ≤ X)
    (hz₀ : 2 ≤ ⌊(X : ℝ) ^ c_z⌋₊)
    (hz : ⌊(X : ℝ) ^ c_z⌋₊ ≤ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊)
    (hDlo1 : 1 ≤ ⌊(X : ℝ) ^ (5 / 10000 : ℝ)⌋₊)
    (hP0 : 1 ≤ P₀) (hP01 : P₀ < P₁) (hP1_2 : P₁ ≤ 2 * P₀)
    (hP0_z : ⌊(X : ℝ) ^ (95 / 1000 : ℝ)⌋₊ ≤ P₀)
    (hP1_y : (P₁ : ℝ) ≤ ((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (100 / 137 : ℝ))
    (hDP1 : 1 ≤ D_P) (hz₀_DP : (⌊(X : ℝ) ^ c_z⌋₊ : ℝ) ≤ D_P)
    (hDP_le_Dhi : D_P ≤ (X : ℝ) ^ (585 / 1000 : ℝ))
    (hDP_P1 : D_P * (P₁ : ℝ) ≤ (X : ℝ) ^ (585 / 1000 : ℝ))
    -- Eventual clean polynomial/log bounds proved once for `X`:
    (hU1 : 1 ≤ ⌊(X : ℝ) ^ (95 / 1000 : ℝ)⌋₊)
    (hU_sq_hi : 2 * (X : ℝ) ^ (190 / 1000 : ℝ) ≤ 4 * (X : ℝ) ^ (21355 / 100000 : ℝ))
    (hU_sqrt_hi : 2 * (X : ℝ) ^ (42701 / 100000 / 2 : ℝ) ≤ 4 * (X : ℝ) ^ (21355 / 100000 : ℝ))
    (hU_div_hi : 2 * ((X : ℝ) ^ (42701 / 100000 : ℝ) / (X : ℝ) ^ (95 / 1000 : ℝ)) ≤ 2 * (X : ℝ) ^ (372 / 1000 : ℝ))
    (hP1_hi_tI : (P₁ : ℝ) + 1 ≤ (X : ℝ) ^ (430 / 1000 : ℝ))
    (hDlo_Dhi_X : 2 * (X : ℝ) ^ (5 / 10000 : ℝ) * (X : ℝ) ^ (585 / 1000 : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ))
    (hNmax_X : (X : ℝ) ^ (2135 / 10000 : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ))
    (hB2_ev : 4 * (X : ℝ) ^ (3725 / 10000 : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ))
    (hA2_ev1 : 8 * (X : ℝ) ^ (21355 / 100000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hA2_ev2 : 16 * (X : ℝ) ^ (2105 / 10000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hAB_ev : 4 * (X : ℝ) ^ (5855 / 10000 : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ))
    (hlog_4000 : 1 + Real.log (X : ℝ) ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hlog_2000 : 1 + Real.log (X : ℝ) ≤ (1 + 2000 : ℝ) * (X : ℝ) ^ (1 / 2000 : ℝ))
    (hCbox : (expBoxCount ⌊(X : ℝ) ^ c_z⌋₊ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ η + 2) ^
      (Nat.floor (Real.log ((X : ℝ) ^ (585 / 1000 : ℝ)) / Real.log (⌊(X : ℝ) ^ c_z⌋₊ : ℝ)) + 1) ≤ C_box) :
    let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
    let A : Finset ℕ := Finset.Ioc X (X + H)
    let D_lo : ℝ := (X : ℝ) ^ (5 / 10000 : ℝ)
    let D_hi : ℝ := (X : ℝ) ^ (585 / 1000 : ℝ)
    let z₀ : ℕ := ⌊(X : ℝ) ^ c_z⌋₊
    let z : ℕ := ⌊D_hi ^ (1 / 4 : ℝ)⌋₊
    let E : ℕ → ℝ := expBoxUpper z₀ z η
    let W_ab : ℝ := max 1 C_div5 * (X : ℝ) ^ (c_z / 12 : ℝ) * (1 + Real.log (X : ℝ))
    let B_cross : ℝ := ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * ((C_box : ℝ) *
      (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
        (W_ab * (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
          W_ab * (1 + Real.log (X : ℝ)) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ)))))
    |∑ k ∈ Finset.Ioc P₀ P₁, ArithmeticFunction.vonMangoldt k *
        ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
          (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
            ((((A.filter (fun m ↦ k * d_lo * d_hi ∣ m)).card : ℝ) -
              (H : ℝ) / ((k * d_lo * d_hi : ℕ) : ℝ)))| ≤
      2 * ((C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ)) * C_tI * ((1 + 2000 : ℝ) * C_div2) *
        (X : ℝ) ^ (498 / 1000 : ℝ)) + 4 * B_cross := by
  intro H A D_lo D_hi z₀ z E W_ab B_cross
  exact vaughan_block_decomp hU1 hP0_z
    (fun k ↦ ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
      (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
        ((((A.filter (fun m ↦ k * d_lo * d_hi ∣ m)).card : ℝ) -
          (H : ℝ) / ((k * d_lo * d_hi : ℕ) : ℝ))))
    (vaughan_block_I1_bound htI hcross hCcr_nn hη hcz hCdiv2 hCw1 hCdiv5
      hdiv2 hdiv_4 hdiv_5 hX_tI hX_cr hX10 hz₀ hz hDlo1 hP0 hP01 hP1_2 hDP1 hz₀_DP
      hDP_le_Dhi hDP_P1 hU1 hU_sq_hi hP1_hi_tI hDlo_Dhi_X hNmax_X hB2_ev hA2_ev1 hA2_ev2 hAB_ev
      hlog_4000 hCbox)
    (vaughan_block_I2_bound htI hcross hCcr_nn hη hcz hCdiv2 hCw1 hCdiv5
      hdiv2 hdiv_4 hdiv_5 hX_tI hX_cr hX10 hz₀ hz hDlo1 hP0 hP01 hP1_2 hDP1 hz₀_DP
      hDP_le_Dhi hDP_P1 hU1 hU_sq_hi hP1_hi_tI hDlo_Dhi_X hNmax_X hB2_ev hA2_ev1 hA2_ev2 hAB_ev
      hlog_4000 hlog_2000 hCbox)
    (vaughan_block_II_bound hcross hCcr_nn hη hcz hCw1 hCdiv5 hdiv_4 hdiv_5
      hX_cr hX10 hz₀ hz hDlo1 hP0 hP01 hP1_2 hP0_z hP1_y hDP1 hz₀_DP hDP_le_Dhi hDP_P1
      hU1 hU_sqrt_hi hU_div_hi hB2_ev hA2_ev1 hA2_ev2 hAB_ev hlog_4000 hCbox)

private lemma richert_final_A_bound
    {C_bil C_tI C_cr C_div2 C_w ε C_log K2 L : ℝ} {C_box X : ℕ}
    (hX_pos : (0 : ℝ) < (X : ℝ)) (hX_ge1 : (1 : ℝ) ≤ (X : ℝ))
    (hCbil : 0 ≤ C_bil) (hCtI : 0 ≤ C_tI) (hCcr : 0 ≤ C_cr)
    (hCdiv2 : 0 ≤ C_div2) (hCw : 1 ≤ C_w)
    (hε : 0 < ε) (hK2_ge1 : 1 ≤ K2) (hL_ge1 : 1 ≤ L) (h1L_nn : 0 ≤ L) (hClog_ge1 : 1 ≤ C_log)
    (hN1_bd : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ K2 * L)
    (hN2_le : ((Nat.log 2 X + 2 : ℕ) : ℝ) ≤ K2 * L)
    (hlog2_sq : (Real.log (X : ℝ)) ^ 2 ≤ L ^ 2)
    (hL_pow : ∀ m : ℕ, L ^ m ≤ C_log ^ m * (X : ℝ) ^ ((m : ℝ) * ε))
    (hrp_498 : (X : ℝ) ^ (498 / 1000 : ℝ) ≤ (X : ℝ) ^ (4985 / 10000 : ℝ))
    (hrp_tI : (X : ℝ) ^ (1 / 2000 : ℝ) * (X : ℝ) ^ (498 / 1000 : ℝ) = (X : ℝ) ^ (4985 / 10000 : ℝ))
    (hrp_215 : ((X : ℝ) ^ (215 / 1000 : ℝ) + 1) * (X : ℝ) ^ (2135 / 10000 : ℝ) ≤
      2 * (X : ℝ) ^ (4985 / 10000 : ℝ))
    (hrp_2135 : (X : ℝ) ^ (2135 / 10000 : ℝ) ≤ (X : ℝ) ^ (4985 / 10000 : ℝ))
    (hA_ev : ((C_box : ℝ) * C_bil * C_div2 + 4 * (C_box : ℝ) * C_cr * C_w ^ 4 +
        2 * C_div2 * C_tI * (1 + 2000 : ℝ) * C_div2 + 3) * K2 ^ 5 * C_log ^ 7 *
        (X : ℝ) ^ (4985 / 10000 + 7 * ε : ℝ) ≤ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) :
    let B_prime : ℝ := ((X : ℝ) ^ (215 / 1000 : ℝ) + 1) * ((Nat.log 2 X + 1 : ℕ) : ℝ) *
      (X : ℝ) ^ (2135 / 10000 : ℝ)
    let B_single : ℝ := L * (X : ℝ) ^ (2135 / 10000 : ℝ)
    ((Nat.log 2 X + 2 : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 2 *
        ((C_box : ℝ) * C_bil * C_div2 * (K2 * L) ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) +
          (4 * ((C_box : ℝ) * C_cr * C_w ^ 4 * (K2 * L) ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ)) +
            2 * ((C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ)) * C_tI * ((1 + 2000 : ℝ) * C_div2) *
              (X : ℝ) ^ (498 / 1000 : ℝ)) +
            B_single + B_prime)) ≤
      (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
  intro B_prime B_single
  set C_A : ℝ := (C_box : ℝ) * C_bil * C_div2 + 4 * (C_box : ℝ) * C_cr * C_w ^ 4 +
    2 * C_div2 * C_tI * (1 + 2000 : ℝ) * C_div2 + 3
  have hC_A_nn : 0 ≤ C_A := by dsimp [C_A]; positivity
  have hL_mono : ∀ {a b : ℕ}, a ≤ b → L ^ a ≤ L ^ b := fun h ↦ pow_le_pow_right₀ hL_ge1 h
  have hK_mono : ∀ {a b : ℕ}, a ≤ b → K2 ^ a ≤ K2 ^ b := fun h ↦ pow_le_pow_right₀ hK2_ge1 h
  have hK2_nn : 0 ≤ K2 := zero_le_one.trans hK2_ge1
  have hKL_nn : 0 ≤ K2 * L := mul_nonneg hK2_nn h1L_nn
  have ht_1 : (K2 * L) ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) ≤
      K2 ^ 4 * L ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by
    have h1 : (K2 * L) ^ 2 ≤ K2 ^ 4 * L ^ 4 := by
      rw [mul_pow]
      exact mul_le_mul (hK_mono (by omega)) (hL_mono (by omega)) (sq_nonneg _) (pow_nonneg hK2_nn 4)
    exact mul_le_mul h1 hrp_498 (Real.rpow_nonneg hX_pos.le _) (by positivity)
  have ht_2 : (C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ)) * C_tI * ((1 + 2000 : ℝ) * C_div2) *
        (X : ℝ) ^ (498 / 1000 : ℝ) ≤
      C_div2 * C_tI * (1 + 2000 : ℝ) * C_div2 * (K2 ^ 4 * L ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ)) := by
    have h1 : 1 ≤ K2 ^ 4 * L ^ 4 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK2_ge1) (one_le_pow₀ hL_ge1)
    calc (C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ)) * C_tI * ((1 + 2000 : ℝ) * C_div2) * (X : ℝ) ^ (498 / 1000 : ℝ)
      = (C_div2 * C_tI * (1 + 2000 : ℝ) * C_div2) *
          (1 * ((X : ℝ) ^ (1 / 2000 : ℝ) * (X : ℝ) ^ (498 / 1000 : ℝ))) := by ring
    _ ≤ (C_div2 * C_tI * (1 + 2000 : ℝ) * C_div2) *
          ((K2 ^ 4 * L ^ 4) * (X : ℝ) ^ (4985 / 10000 : ℝ)) := by
          rw [hrp_tI]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hX_pos.le _))
            (by positivity)
    _ = _ := by ring
  have ht_3 : B_single + B_prime ≤ 3 * (K2 ^ 4 * L ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ)) := by
    have hK14 : K2 ≤ K2 ^ 4 := by simpa only [pow_one] using hK_mono (by omega : 1 ≤ 4)
    have hL14 : L ≤ L ^ 4 := by simpa only [pow_one] using hL_mono (by omega : 1 ≤ 4)
    have hb1 : B_single ≤ 1 * (K2 ^ 4 * L ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ)) := by
      dsimp [B_single]
      have h1 : L ≤ K2 ^ 4 * L ^ 4 := by
        calc L = 1 * L := (one_mul L).symm
          _ ≤ K2 ^ 4 * L ^ 4 := mul_le_mul (one_le_pow₀ hK2_ge1) hL14 h1L_nn (by positivity)
      calc L * (X : ℝ) ^ (2135 / 10000 : ℝ)
        ≤ (K2 ^ 4 * L ^ 4) * (X : ℝ) ^ (4985 / 10000 : ℝ) :=
            mul_le_mul h1 hrp_2135 (Real.rpow_nonneg hX_pos.le _) (by positivity)
        _ = 1 * (K2 ^ 4 * L ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ)) := by ring
    have hb2 : B_prime ≤ 2 * (K2 ^ 4 * L ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ)) := by
      dsimp [B_prime]
      have hN1' : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ K2 ^ 4 * L ^ 4 := by
        calc ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ K2 * L := hN1_bd
          _ ≤ K2 ^ 4 * L ^ 4 := mul_le_mul hK14 hL14 h1L_nn (by positivity)
      calc ((X : ℝ) ^ (215 / 1000 : ℝ) + 1) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * (X : ℝ) ^ (2135 / 10000 : ℝ)
        = ((Nat.log 2 X + 1 : ℕ) : ℝ) * (((X : ℝ) ^ (215 / 1000 : ℝ) + 1) * (X : ℝ) ^ (2135 / 10000 : ℝ)) := by ring
      _ ≤ (K2 ^ 4 * L ^ 4) * (2 * (X : ℝ) ^ (4985 / 10000 : ℝ)) :=
            mul_le_mul hN1' hrp_215 (by positivity) (by positivity)
      _ = 2 * (K2 ^ 4 * L ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ)) := by ring
    linarith only [hb1, hb2]
  have hsum_A :
      ((C_box : ℝ) * C_bil * C_div2 * (K2 * L) ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) +
        (4 * ((C_box : ℝ) * C_cr * C_w ^ 4 * (K2 * L) ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ)) +
          2 * ((C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ)) * C_tI * ((1 + 2000 : ℝ) * C_div2) *
            (X : ℝ) ^ (498 / 1000 : ℝ)) +
          B_single + B_prime)) ≤
        C_A * (K2 ^ 4 * L ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ)) := by
    have h_eq4 : (K2 * L) ^ 4 = K2 ^ 4 * L ^ 4 := mul_pow K2 L 4
    dsimp [C_A]
    calc _ ≤ (C_box : ℝ) * C_bil * C_div2 * (K2 ^ 4 * L ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ)) +
          (4 * ((C_box : ℝ) * C_cr * C_w ^ 4 * (K2 ^ 4 * L ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ))) +
            2 * (C_div2 * C_tI * (1 + 2000 : ℝ) * C_div2 * (K2 ^ 4 * L ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ))) +
            3 * (K2 ^ 4 * L ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ))) := by
            have h4 := mul_le_mul_of_nonneg_left ht_1 (by positivity : 0 ≤ (C_box : ℝ) * C_bil * C_div2)
            have ht2_2 : 2 * ((C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ)) * C_tI * ((1 + 2000 : ℝ) * C_div2) *
                  (X : ℝ) ^ (498 / 1000 : ℝ)) ≤
                2 * (C_div2 * C_tI * (1 + 2000 : ℝ) * C_div2 * (K2 ^ 4 * L ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ))) :=
              mul_le_mul_of_nonneg_left ht_2 (by norm_num)
            rw [h_eq4]
            linarith only [h4, ht2_2, ht_3]
      _ = _ := by ring
  have hpref : ((Nat.log 2 X + 2 : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ K2 * L ^ 3 := by
    calc ((Nat.log 2 X + 2 : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 2
      ≤ (K2 * L) * L ^ 2 := mul_le_mul hN2_le hlog2_sq (sq_nonneg _) (by positivity)
      _ = K2 * L ^ 3 := by ring
  have hL7 : K2 * L ^ 3 * (C_A * (K2 ^ 4 * L ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ))) =
      C_A * K2 ^ 5 * L ^ 7 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by ring
  have hL7_bd := hL_pow 7
  have h7_add : (X : ℝ) ^ ((7 : ℝ) * ε) * (X : ℝ) ^ (4985 / 10000 : ℝ) =
      (X : ℝ) ^ (4985 / 10000 + 7 * ε : ℝ) := by
    rw [← Real.rpow_add hX_pos, add_comm]
  have hsum_A_nn : 0 ≤
      ((C_box : ℝ) * C_bil * C_div2 * (K2 * L) ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) +
        (4 * ((C_box : ℝ) * C_cr * C_w ^ 4 * (K2 * L) ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ)) +
          2 * ((C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ)) * C_tI * ((1 + 2000 : ℝ) * C_div2) *
            (X : ℝ) ^ (498 / 1000 : ℝ)) +
          B_single + B_prime)) := by
    have hBs_nn : 0 ≤ B_single := by dsimp [B_single]; exact mul_nonneg h1L_nn (Real.rpow_nonneg hX_pos.le _)
    have hBp_nn : 0 ≤ B_prime := by
      dsimp [B_prime]
      exact mul_nonneg (mul_nonneg (add_nonneg (Real.rpow_nonneg hX_pos.le _) zero_le_one)
        (Nat.cast_nonneg _)) (Real.rpow_nonneg hX_pos.le _)
    have ht1_nn : 0 ≤ (C_box : ℝ) * C_bil * C_div2 * (K2 * L) ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) := by positivity
    have ht2_nn : 0 ≤ 4 * ((C_box : ℝ) * C_cr * C_w ^ 4 * (K2 * L) ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ)) := by positivity
    have ht3_nn : 0 ≤ 2 * ((C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ)) * C_tI * ((1 + 2000 : ℝ) * C_div2) *
        (X : ℝ) ^ (498 / 1000 : ℝ)) := by positivity
    exact add_nonneg ht1_nn (add_nonneg (add_nonneg (add_nonneg ht2_nn ht3_nn) hBs_nn) hBp_nn)
  have hKL3_nn : 0 ≤ K2 * L ^ 3 := mul_nonneg hK2_nn (pow_nonneg h1L_nn 3)
  refine (mul_le_mul hpref hsum_A hsum_A_nn hKL3_nn).trans ?_
  calc (K2 * L ^ 3) * (C_A * (K2 ^ 4 * L ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ)))
    = C_A * K2 ^ 5 * L ^ 7 * (X : ℝ) ^ (4985 / 10000 : ℝ) := hL7
    _ ≤ C_A * K2 ^ 5 * (C_log ^ 7 * (X : ℝ) ^ ((7 : ℝ) * ε)) * (X : ℝ) ^ (4985 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL7_bd (mul_nonneg hC_A_nn (pow_nonneg hK2_nn 5)))
            (Real.rpow_nonneg hX_pos.le _)
    _ = (C_A * K2 ^ 5 * C_log ^ 7) * ((X : ℝ) ^ ((7 : ℝ) * ε) * (X : ℝ) ^ (4985 / 10000 : ℝ)) := by
          rw [← mul_assoc (C_A * K2 ^ 5) (C_log ^ 7), mul_assoc (C_A * K2 ^ 5 * C_log ^ 7)]
    _ = (C_A * K2 ^ 5 * C_log ^ 7) * (X : ℝ) ^ (4985 / 10000 + 7 * ε : ℝ) := by rw [h7_add]
    _ ≤ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := hA_ev

private lemma richert_final_H_bound
    {c_z C_div5 ε C_log K2 L : ℝ} {C_box X H : ℕ}
    (hX_pos : (0 : ℝ) < (X : ℝ)) (hCdiv5 : 0 ≤ C_div5)
    (hK2_ge1 : 1 ≤ K2) (hL_ge1 : 1 ≤ L) (h1L_nn : 0 ≤ L) (hClog_ge1 : 1 ≤ C_log)
    (hN2_le : ((Nat.log 2 X + 2 : ℕ) : ℝ) ≤ K2 * L)
    (hlog2_sq : (Real.log (X : ℝ)) ^ 2 ≤ L ^ 2)
    (hL_pow : ∀ m : ℕ, L ^ m ≤ C_log ^ m * (X : ℝ) ^ ((m : ℝ) * ε))
    (hrp_cz1 : (X : ℝ) ^ (5 * (c_z / 12) - c_z) ≤ (X : ℝ) ^ (-(c_z / 2)))
    (hrp_cz2 : (X : ℝ) ^ (-c_z) ≤ (X : ℝ) ^ (-(c_z / 2)))
    (hrp_cz3 : (X : ℝ) ^ (6 * (c_z / 12) - c_z) = (X : ℝ) ^ (-(c_z / 2)))
    (hrp_cz4 : (X : ℝ) ^ (c_z / 12 - c_z) ≤ (X : ℝ) ^ (-(c_z / 2)))
    (hH_ev : (4 * (C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) + 4 * (C_box : ℝ) +
        16 * (C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) +
        16 * (C_box : ℝ) * (max 1 C_div5)) * K2 ^ 5 * C_log ^ 11 * (X : ℝ) ^ (11 * ε : ℝ) ≤
      (1 / 2 : ℝ) * (X : ℝ) ^ (c_z / 2 : ℝ)) :
    ((Nat.log 2 X + 2 : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 2 *
        (4 * (C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) * (H : ℝ) * (X : ℝ) ^ (5 * (c_z / 12) - c_z) +
          4 * (C_box : ℝ) * L ^ 4 * (H : ℝ) * (X : ℝ) ^ (-c_z) +
          4 * (4 * (C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) *
              (K2 * L) ^ 2 * L * (H : ℝ) * (X : ℝ) ^ (6 * (c_z / 12) - c_z) +
            4 * (C_box : ℝ) * (max 1 C_div5) * (K2 * L) ^ 2 * L ^ 6 * (H : ℝ) * (X : ℝ) ^ (c_z / 12 - c_z))) ≤
      (1 / 2 : ℝ) * (H : ℝ) := by
  set C_H : ℝ := 4 * (C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) + 4 * (C_box : ℝ) +
    16 * (C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) +
    16 * (C_box : ℝ) * (max 1 C_div5)
  have hC_H_nn : 0 ≤ C_H := by dsimp [C_H]; positivity
  have hL_mono : ∀ {a b : ℕ}, a ≤ b → L ^ a ≤ L ^ b := fun h ↦ pow_le_pow_right₀ hL_ge1 h
  have hK_mono : ∀ {a b : ℕ}, a ≤ b → K2 ^ a ≤ K2 ^ b := fun h ↦ pow_le_pow_right₀ hK2_ge1 h
  have hK2_nn : 0 ≤ K2 := zero_le_one.trans hK2_ge1
  have hsum_H :
      (4 * (C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) * (H : ℝ) * (X : ℝ) ^ (5 * (c_z / 12) - c_z) +
        4 * (C_box : ℝ) * L ^ 4 * (H : ℝ) * (X : ℝ) ^ (-c_z) +
        4 * (4 * (C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) *
            (K2 * L) ^ 2 * L * (H : ℝ) * (X : ℝ) ^ (6 * (c_z / 12) - c_z) +
          4 * (C_box : ℝ) * (max 1 C_div5) * (K2 * L) ^ 2 * L ^ 6 * (H : ℝ) * (X : ℝ) ^ (c_z / 12 - c_z))) ≤
        C_H * K2 ^ 2 * L ^ 8 * (H : ℝ) * (X : ℝ) ^ (-(c_z / 2)) := by
    have hmax_nn : 0 ≤ max 1 C_div5 := le_trans zero_le_one (le_max_left _ _)
    have h1KL8 : 1 ≤ K2 ^ 2 * L ^ 8 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK2_ge1) (one_le_pow₀ hL_ge1)
    have ha1 : 4 * (C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) * (H : ℝ) * (X : ℝ) ^ (5 * (c_z / 12) - c_z) ≤
        4 * (C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) * (K2 ^ 2 * L ^ 8 * (H : ℝ) * (X : ℝ) ^ (-(c_z / 2))) := by
      have h1 : (H : ℝ) * (X : ℝ) ^ (5 * (c_z / 12) - c_z) ≤ K2 ^ 2 * L ^ 8 * (H : ℝ) * (X : ℝ) ^ (-(c_z / 2)) := by
        calc (H : ℝ) * (X : ℝ) ^ (5 * (c_z / 12) - c_z)
          = 1 * ((H : ℝ) * (X : ℝ) ^ (5 * (c_z / 12) - c_z)) := (one_mul _).symm
          _ ≤ (K2 ^ 2 * L ^ 8) * ((H : ℝ) * (X : ℝ) ^ (-(c_z / 2))) :=
                mul_le_mul h1KL8 (mul_le_mul_of_nonneg_left hrp_cz1 (Nat.cast_nonneg _)) (by positivity) (by positivity)
          _ = _ := by ring
      calc _ = (4 * (C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1)) * ((H : ℝ) * (X : ℝ) ^ (5 * (c_z / 12) - c_z)) := by ring
        _ ≤ (4 * (C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1)) * (K2 ^ 2 * L ^ 8 * (H : ℝ) * (X : ℝ) ^ (-(c_z / 2))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
    have ha2 : 4 * (C_box : ℝ) * L ^ 4 * (H : ℝ) * (X : ℝ) ^ (-c_z) ≤
        4 * (C_box : ℝ) * (K2 ^ 2 * L ^ 8 * (H : ℝ) * (X : ℝ) ^ (-(c_z / 2))) := by
      have h1 : L ^ 4 ≤ K2 ^ 2 * L ^ 8 := by
        calc L ^ 4 = 1 * L ^ 4 := (one_mul _).symm
          _ ≤ K2 ^ 2 * L ^ 8 := mul_le_mul (one_le_pow₀ hK2_ge1) (hL_mono (by omega)) (by positivity) (by positivity)
      calc 4 * (C_box : ℝ) * L ^ 4 * (H : ℝ) * (X : ℝ) ^ (-c_z)
        = 4 * (C_box : ℝ) * (L ^ 4 * ((H : ℝ) * (X : ℝ) ^ (-c_z))) := by ring
        _ ≤ 4 * (C_box : ℝ) * ((K2 ^ 2 * L ^ 8) * ((H : ℝ) * (X : ℝ) ^ (-(c_z / 2)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h1 (mul_le_mul_of_nonneg_left hrp_cz2 (Nat.cast_nonneg _))
                (by positivity) (by positivity)) (by positivity)
        _ = _ := by ring
    have ha3 : 4 * (4 * (C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) *
          (K2 * L) ^ 2 * L * (H : ℝ) * (X : ℝ) ^ (6 * (c_z / 12) - c_z)) ≤
        16 * (C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) *
          (K2 ^ 2 * L ^ 8 * (H : ℝ) * (X : ℝ) ^ (-(c_z / 2))) := by
      have hL3_8 : (K2 * L) ^ 2 * L ≤ K2 ^ 2 * L ^ 8 := by
        rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left
          (by rw [← pow_succ]; exact hL_mono (by omega)) (sq_nonneg _)
      rw [hrp_cz3]
      calc _ = 16 * (C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) *
            (((K2 * L) ^ 2 * L) * ((H : ℝ) * (X : ℝ) ^ (-(c_z / 2)))) := by ring
        _ ≤ 16 * (C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) *
            ((K2 ^ 2 * L ^ 8) * ((H : ℝ) * (X : ℝ) ^ (-(c_z / 2)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL3_8 (by positivity)) (by positivity)
        _ = _ := by ring
    have ha4 : 4 * (4 * (C_box : ℝ) * (max 1 C_div5) * (K2 * L) ^ 2 * L ^ 6 * (H : ℝ) *
          (X : ℝ) ^ (c_z / 12 - c_z)) ≤
        16 * (C_box : ℝ) * (max 1 C_div5) * (K2 ^ 2 * L ^ 8 * (H : ℝ) * (X : ℝ) ^ (-(c_z / 2))) := by
      have hKL8 : (K2 * L) ^ 2 * L ^ 6 = K2 ^ 2 * L ^ 8 := by ring
      calc _ = 16 * (C_box : ℝ) * (max 1 C_div5) * (K2 ^ 2 * L ^ 8) * ((H : ℝ) * (X : ℝ) ^ (c_z / 12 - c_z)) := by
            rw [← hKL8]; ring
        _ ≤ 16 * (C_box : ℝ) * (max 1 C_div5) * (K2 ^ 2 * L ^ 8) * ((H : ℝ) * (X : ℝ) ^ (-(c_z / 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrp_cz4 (Nat.cast_nonneg _)) (by positivity)
        _ = _ := by ring
    dsimp [C_H]; linarith only [ha1, ha2, ha3, ha4]
  have hpref : ((Nat.log 2 X + 2 : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ K2 * L ^ 3 := by
    calc ((Nat.log 2 X + 2 : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 2
      ≤ (K2 * L) * L ^ 2 := mul_le_mul hN2_le hlog2_sq (sq_nonneg _) (by positivity)
      _ = K2 * L ^ 3 := by ring
  have hK3_5 : K2 ^ 3 ≤ K2 ^ 5 := hK_mono (by omega)
  have hL11 := hL_pow 11
  have hneg_cancel : (X : ℝ) ^ (c_z / 2 : ℝ) * (X : ℝ) ^ (-(c_z / 2)) = 1 := by
    rw [← Real.rpow_add hX_pos, add_neg_cancel, Real.rpow_zero]
  have hsum_H_nn : 0 ≤
      (4 * (C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) * (H : ℝ) * (X : ℝ) ^ (5 * (c_z / 12) - c_z) +
        4 * (C_box : ℝ) * L ^ 4 * (H : ℝ) * (X : ℝ) ^ (-c_z) +
        4 * (4 * (C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) *
            (K2 * L) ^ 2 * L * (H : ℝ) * (X : ℝ) ^ (6 * (c_z / 12) - c_z) +
          4 * (C_box : ℝ) * (max 1 C_div5) * (K2 * L) ^ 2 * L ^ 6 * (H : ℝ) * (X : ℝ) ^ (c_z / 12 - c_z))) := by
    have hmax_nn : 0 ≤ max 1 C_div5 := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hKL3_nn : 0 ≤ K2 * L ^ 3 := mul_nonneg hK2_nn (pow_nonneg h1L_nn 3)
  refine (mul_le_mul hpref hsum_H hsum_H_nn hKL3_nn).trans ?_
  calc (K2 * L ^ 3) * (C_H * K2 ^ 2 * L ^ 8 * (H : ℝ) * (X : ℝ) ^ (-(c_z / 2)))
    = C_H * (K2 ^ 3 * L ^ 11) * (H : ℝ) * (X : ℝ) ^ (-(c_z / 2)) := by ring
    _ ≤ C_H * (K2 ^ 5 * (C_log ^ 11 * (X : ℝ) ^ ((11 : ℝ) * ε))) * (H : ℝ) * (X : ℝ) ^ (-(c_z / 2)) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul hK3_5 hL11 (by positivity) (by positivity)) hC_H_nn) (Nat.cast_nonneg _)) (by positivity)
    _ = ((C_H * K2 ^ 5 * C_log ^ 11) * (X : ℝ) ^ (11 * ε : ℝ)) * ((H : ℝ) * (X : ℝ) ^ (-(c_z / 2))) := by
          ring
    _ ≤ ((1 / 2 : ℝ) * (X : ℝ) ^ (c_z / 2 : ℝ)) * ((H : ℝ) * (X : ℝ) ^ (-(c_z / 2))) :=
          mul_le_mul_of_nonneg_right hH_ev (by positivity)
    _ = (1 / 2 : ℝ) * (H : ℝ) * ((X : ℝ) ^ (c_z / 2 : ℝ) * (X : ℝ) ^ (-(c_z / 2))) := by ring
    _ = (1 / 2 : ℝ) * (H : ℝ) := by rw [hneg_cancel, mul_one]

private lemma richert_final_Z_bound
    {c_z C_div5 ε C_log K2 L : ℝ} {C_box X : ℕ}
    (hX_pos : (0 : ℝ) < (X : ℝ))
    (hCdiv5 : 0 ≤ C_div5)
    (hK2_ge1 : 1 ≤ K2) (hL_ge1 : 1 ≤ L) (h1L_nn : 0 ≤ L) (hClog_ge1 : 1 ≤ C_log)
    (hN2_le : ((Nat.log 2 X + 2 : ℕ) : ℝ) ≤ K2 * L)
    (hlog2_sq : (Real.log (X : ℝ)) ^ 2 ≤ L ^ 2)
    (hL_pow : ∀ m : ℕ, L ^ m ≤ C_log ^ m * (X : ℝ) ^ ((m : ℝ) * ε))
    (hrp_z1 : (X : ℝ) ^ (5 * (c_z / 12) + 585 / 4000 : ℝ) ≤
      (X : ℝ) ^ (1465 / 10000 + 1 / 4000 : ℝ))
    (hrp_z2 : (X : ℝ) ^ (6 * (c_z / 12) + 585 / 4000 : ℝ) ≤
      (X : ℝ) ^ (1465 / 10000 + 1 / 4000 : ℝ))
    (hZ_ev :
      ((((C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) +
          4 * (C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12))) *
        K2 ^ 5 * C_log ^ 6) * (X : ℝ) ^ (1465 / 10000 + 1 / 4000 + 6 * ε : ℝ)) ≤
        (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) :
    ((Nat.log 2 X + 2 : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 2 *
        ((C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * (X : ℝ) ^ (5 * (c_z / 12) + 585 / 4000 : ℝ) +
          4 * ((C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) *
            (K2 * L) ^ 2 * L * (X : ℝ) ^ (6 * (c_z / 12) + 585 / 4000 : ℝ))) ≤
      (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
  let C_Z : ℝ := (C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) +
    4 * (C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12))
  have hmax_nn : 0 ≤ max 1 C_div5 := le_trans zero_le_one (le_max_left _ _)
  have hC_Z_nn : 0 ≤ C_Z := by dsimp [C_Z]; positivity
  have hK2_nn : 0 ≤ K2 := le_trans zero_le_one hK2_ge1
  have h1KL : 1 ≤ (K2 * L) ^ 2 * L := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hK2_ge1 hL_ge1)) hL_ge1
  have hsum_Z :
      ((C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * (X : ℝ) ^ (5 * (c_z / 12) + 585 / 4000 : ℝ) +
        4 * ((C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) *
          (K2 * L) ^ 2 * L * (X : ℝ) ^ (6 * (c_z / 12) + 585 / 4000 : ℝ))) ≤
        C_Z * (K2 ^ 2 * L ^ 3 * (X : ℝ) ^ (1465 / 10000 + 1 / 4000 : ℝ)) := by
    dsimp [C_Z]
    have ha1 : (C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * (X : ℝ) ^ (5 * (c_z / 12) + 585 / 4000 : ℝ) ≤
        (C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * (K2 ^ 2 * L ^ 3 * (X : ℝ) ^ (1465 / 10000 + 1 / 4000 : ℝ)) := by
      have h1 : (X : ℝ) ^ (5 * (c_z / 12) + 585 / 4000 : ℝ) ≤
          (K2 ^ 2 * L ^ 3) * (X : ℝ) ^ (1465 / 10000 + 1 / 4000 : ℝ) := by
        have : (K2 * L) ^ 2 * L = K2 ^ 2 * L ^ 3 := by ring
        calc (X : ℝ) ^ (5 * (c_z / 12) + 585 / 4000 : ℝ)
          = 1 * (X : ℝ) ^ (5 * (c_z / 12) + 585 / 4000 : ℝ) := (one_mul _).symm
          _ ≤ (K2 ^ 2 * L ^ 3) * (X : ℝ) ^ (1465 / 10000 + 1 / 4000 : ℝ) :=
                mul_le_mul (this ▸ h1KL) hrp_z1 (Real.rpow_nonneg hX_pos.le _) (by positivity)
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have ha2 : 4 * ((C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) *
          (K2 * L) ^ 2 * L * (X : ℝ) ^ (6 * (c_z / 12) + 585 / 4000 : ℝ)) ≤
        4 * (C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) *
          (K2 ^ 2 * L ^ 3 * (X : ℝ) ^ (1465 / 10000 + 1 / 4000 : ℝ)) := by
      calc 4 * ((C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) *
            (K2 * L) ^ 2 * L * (X : ℝ) ^ (6 * (c_z / 12) + 585 / 4000 : ℝ))
        = 4 * (C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) *
            (K2 ^ 2 * L ^ 3 * (X : ℝ) ^ (6 * (c_z / 12) + 585 / 4000 : ℝ)) := by ring
      _ ≤ 4 * (C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) *
            (K2 ^ 2 * L ^ 3 * (X : ℝ) ^ (1465 / 10000 + 1 / 4000 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrp_z2 (by positivity)) (by positivity)
    linarith only [ha1, ha2]
  have hpref : ((Nat.log 2 X + 2 : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ K2 * L ^ 3 := by
    calc ((Nat.log 2 X + 2 : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 2
      ≤ (K2 * L) * L ^ 2 := mul_le_mul hN2_le hlog2_sq (sq_nonneg _) (by positivity)
      _ = K2 * L ^ 3 := by ring
  have hL6_bd := hL_pow 6
  have h6_add : (X : ℝ) ^ ((6 : ℝ) * ε) * (X : ℝ) ^ (1465 / 10000 + 1 / 4000 : ℝ) =
      (X : ℝ) ^ (1465 / 10000 + 1 / 4000 + 6 * ε : ℝ) := by
    rw [← Real.rpow_add hX_pos, add_comm]
  have hsum_Z_nn : 0 ≤
      ((C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * (X : ℝ) ^ (5 * (c_z / 12) + 585 / 4000 : ℝ) +
        4 * ((C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) *
          (K2 * L) ^ 2 * L * (X : ℝ) ^ (6 * (c_z / 12) + 585 / 4000 : ℝ))) := by
    positivity
  have hK3_5 : K2 ^ 3 ≤ K2 ^ 5 := pow_le_pow_right₀ hK2_ge1 (by omega)
  calc ((Nat.log 2 X + 2 : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 2 *
        ((C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * (X : ℝ) ^ (5 * (c_z / 12) + 585 / 4000 : ℝ) +
          4 * ((C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) *
            (K2 * L) ^ 2 * L * (X : ℝ) ^ (6 * (c_z / 12) + 585 / 4000 : ℝ)))
    ≤ (K2 * L ^ 3) * (C_Z * (K2 ^ 2 * L ^ 3 * (X : ℝ) ^ (1465 / 10000 + 1 / 4000 : ℝ))) :=
        mul_le_mul hpref hsum_Z hsum_Z_nn (by positivity)
    _ ≤ C_Z * (K2 ^ 5 * L ^ 6) * (X : ℝ) ^ (1465 / 10000 + 1 / 4000 : ℝ) := by
          calc (K2 * L ^ 3) * (C_Z * (K2 ^ 2 * L ^ 3 * (X : ℝ) ^ (1465 / 10000 + 1 / 4000 : ℝ)))
            = C_Z * (K2 ^ 3 * L ^ 6) * (X : ℝ) ^ (1465 / 10000 + 1 / 4000 : ℝ) := by ring
            _ ≤ C_Z * (K2 ^ 5 * L ^ 6) * (X : ℝ) ^ (1465 / 10000 + 1 / 4000 : ℝ) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hK3_5 (pow_nonneg h1L_nn 6)) hC_Z_nn)
                    (Real.rpow_nonneg hX_pos.le _)
    _ ≤ C_Z * (K2 ^ 5 * (C_log ^ 6 * (X : ℝ) ^ ((6 : ℝ) * ε))) * (X : ℝ) ^ (1465 / 10000 + 1 / 4000 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hL6_bd (pow_nonneg hK2_nn 5)) hC_Z_nn)
            (Real.rpow_nonneg hX_pos.le _)
    _ = (C_Z * K2 ^ 5 * C_log ^ 6) * ((X : ℝ) ^ ((6 : ℝ) * ε) * (X : ℝ) ^ (1465 / 10000 + 1 / 4000 : ℝ)) := by
          ring
    _ = (C_Z * K2 ^ 5 * C_log ^ 6) * (X : ℝ) ^ (1465 / 10000 + 1 / 4000 + 6 * ε : ℝ) := by
          rw [h6_add]
    _ ≤ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := hZ_ev

private lemma richert_combine_11
    {B_low B_cross T_tI B_single B_prime a1 z1 h1 h2 a2 h3 z2 h4 : ℝ}
    (hL : B_low ≤ a1 + (h1 + z1 + h2))
    (hC : B_cross ≤ a2 + (h3 + z2 + h4)) :
    B_low + ((2 * T_tI + 4 * B_cross) + B_single + B_prime) ≤
      (a1 + (4 * a2 + 2 * T_tI + B_single + B_prime)) + (z1 + 4 * z2) + (h1 + h2 + 4 * (h3 + h4)) := by
  linarith

private lemma richert_mul_sum_le {P B A Z H1 H2 Xh : ℝ}
    (hP : 0 ≤ P) (hH2 : 0 ≤ H2) (hB : B ≤ A + Z + H1)
    (hA : P * A ≤ 1 / 4 * Xh) (hZ : P * Z ≤ 1 / 4 * Xh) (hH : P * H1 ≤ 1 / 2 * H2)
    (hX : Xh ≤ 1 / 2 * H2) :
    P * B ≤ H2 := by
  have hm := mul_le_mul_of_nonneg_left hB hP
  rw [mul_add, mul_add] at hm
  linarith

private lemma richert_final_bound
    {c_z C_bil C_tI C_cr C_div2 C_w C_div5 : ℝ} {C_box : ℕ}
    (hcz : 0 < c_z) (hcz_le : c_z ≤ 1 / 4000)
    (hCbil : 0 ≤ C_bil) (hCtI : 0 ≤ C_tI) (hCcr : 0 ≤ C_cr)
    (hCdiv2 : 0 ≤ C_div2) (hCw : 1 ≤ C_w) (hCdiv5 : 0 ≤ C_div5) :
    ∀ᶠ X : ℕ in Filter.atTop,
      let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
      let z₀ : ℕ := ⌊(X : ℝ) ^ c_z⌋₊
      let z : ℕ := ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊
      let W_ab : ℝ := max 1 C_div5 * (X : ℝ) ^ (c_z / 12 : ℝ) * (1 + Real.log (X : ℝ))
      let B_cross : ℝ := ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * ((C_box : ℝ) *
        (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
          (W_ab * (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
            W_ab * (1 + Real.log (X : ℝ)) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ)))))
      let B_low : ℝ := (C_box : ℝ) *
        (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) +
          ((C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
            (1 + Real.log (X : ℝ)) * (1 + Real.log 1) * (1 + Real.log (X : ℝ)) *
              ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2)))
      let B_vaugh : ℝ := 2 * ((C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ)) * C_tI * ((1 + 2000 : ℝ) * C_div2) *
        (X : ℝ) ^ (498 / 1000 : ℝ)) + 4 * B_cross
      let B_prime : ℝ := ((X : ℝ) ^ (215 / 1000 : ℝ) + 1) * ((Nat.log 2 X + 1 : ℕ) : ℝ) *
        (X : ℝ) ^ (2135 / 10000 : ℝ)
      let B_single : ℝ := (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (2135 / 10000 : ℝ)
      ((Nat.log 2 X + 2 : ℕ) : ℝ) * (B_low + (B_vaugh + B_single + B_prime)) ≤
        (H : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  let ε : ℝ := c_z / 64
  have hε : 0 < ε := by dsimp [ε]; linarith
  let C_log : ℝ := 1 + 1 / ε
  have hClog_nn : 0 ≤ C_log := by dsimp [C_log]; positivity
  let C_A : ℝ := (C_box : ℝ) * C_bil * C_div2 +
    4 * (C_box : ℝ) * C_cr * C_w ^ 4 +
    2 * C_div2 * C_tI * (1 + 2000 : ℝ) * C_div2 + 3
  let C_H : ℝ := 4 * (C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) +
    4 * (C_box : ℝ) +
    16 * (C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) +
    16 * (C_box : ℝ) * (max 1 C_div5)
  let C_Z : ℝ := (C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) +
    4 * (C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12))
  have hC_A_nn : 0 ≤ C_A := by dsimp [C_A]; positivity
  have hC_H_nn : 0 ≤ C_H := by dsimp [C_H]; positivity
  have hC_Z_nn : 0 ≤ C_Z := by dsimp [C_Z]; positivity
  have hX10_ev : ∀ᶠ X : ℕ in Filter.atTop, (10 : ℝ) ≤ (X : ℝ) :=
    (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop).eventually_ge_atTop 10
  have hhalf_z₀_ev : ∀ᶠ X : ℕ in Filter.atTop, (1 / 2 : ℝ) * (X : ℝ) ^ c_z ≤ (⌊(X : ℝ) ^ c_z⌋₊ : ℝ) := by
    have h1 : ∀ᶠ X : ℕ in Filter.atTop, (X : ℝ) ^ (c_z / 2) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ c_z := by
      simpa only [one_mul] using eventually_const_mul_rpow_le (A := 1) (B := 1 / 2) (by norm_num) (by linarith)
    have h2 : ∀ᶠ X : ℕ in Filter.atTop, (2 : ℝ) ≤ (X : ℝ) ^ (c_z / 2) :=
      ((tendsto_rpow_atTop (by positivity : 0 < c_z / 2)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
    filter_upwards [h1, h2] with X h1X h2X
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ c_z)
    have hge2 : (2 : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ c_z := h2X.trans h1X
    linarith
  have hdomA : ∀ᶠ X : ℕ in Filter.atTop,
      (C_A * (1 + 2 / Real.log 2) ^ 5 * C_log ^ 7) * (X : ℝ) ^ (4985 / 10000 + 7 * ε : ℝ) ≤
        (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
    refine eventually_const_mul_rpow_le (by positivity) ?_
    have : ε ≤ 1 / 256000 := by dsimp [ε]; linarith
    linarith
  have hdomZ : ∀ᶠ X : ℕ in Filter.atTop,
      (C_Z * (1 + 2 / Real.log 2) ^ 5 * C_log ^ 6) * (X : ℝ) ^ (1465 / 10000 + 1 / 4000 + 6 * ε : ℝ) ≤
        (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
    refine eventually_const_mul_rpow_le (by positivity) ?_
    have : ε ≤ 1 / 256000 := by dsimp [ε]; linarith
    linarith
  have hdomH : ∀ᶠ X : ℕ in Filter.atTop,
      (C_H * (1 + 2 / Real.log 2) ^ 5 * C_log ^ 11) * (X : ℝ) ^ (11 * ε : ℝ) ≤
        (1 / 2 : ℝ) * (X : ℝ) ^ (c_z / 2 : ℝ) := by
    refine eventually_const_mul_rpow_le (by positivity) ?_
    dsimp [ε]; linarith
  filter_upwards [hX10_ev, hhalf_z₀_ev, hdomA, hdomZ, hdomH] with X hX10 hhalf_z₀ hA_ev hZ_ev hH_ev
  intro H z₀ z W_ab B_cross B_low B_vaugh B_prime B_single
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (X : ℝ) := by linarith only [hX10]
    have h1 := Real.log_le_log (by norm_num) h4
    rw [Real.log_pow] at h1; push_cast at h1
    linarith only [h1, Real.log_two_gt_d9]
  have h1log_bd : 1 + Real.log (X : ℝ) ≤ C_log * (X : ℝ) ^ ε := by
    have hl := log_le_inv_mul_rpow_local hX_ge1 hε
    have h1r : (1 : ℝ) ≤ (X : ℝ) ^ ε := Real.one_le_rpow hX_ge1 hε.le
    dsimp [C_log]
    linarith only [hl, h1r, show (1 + 1 / ε) * (X : ℝ) ^ ε = (X : ℝ) ^ ε + (1 / ε) * (X : ℝ) ^ ε by ring]
  have hlog2_bd : ((Nat.log 2 X + 2 : ℕ) : ℝ) ≤ (1 + 2 / Real.log 2) * (1 + Real.log (X : ℝ)) := by
    have hX_ne : X ≠ 0 := by
      have hX_nat : 10 ≤ X := by exact_mod_cast hX10
      omega
    have hL : (Nat.log 2 X : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := by
      have h2_le : (2 ^ Nat.log 2 X : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 hX_ne
      have hlg := Real.log_le_log (by positivity) h2_le
      rw [Real.log_pow] at hlg
      have hlg2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      exact (le_div_iff₀ hlg2).mpr hlg
    have hlg2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_mul : (1 + 2 / Real.log 2) * (1 + Real.log (X : ℝ)) =
        1 + 2 / Real.log 2 + Real.log (X : ℝ) + 2 * (Real.log (X : ℝ) / Real.log 2) := by ring
    have hnat : ((Nat.log 2 X + 2 : ℕ) : ℝ) = (Nat.log 2 X : ℝ) + 2 := by push_cast; ring
    have h3 : (2 : ℝ) ≤ 1 + 2 / Real.log 2 := by
      have hle1 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
      have h1d : 1 ≤ 1 / Real.log 2 := (one_le_div hlg2).mpr hle1
      linarith only [h1d, show (2 : ℝ) / Real.log 2 = 2 * (1 / Real.log 2) by ring]
    have h_div_nn : 0 ≤ Real.log (X : ℝ) / Real.log 2 := div_nonneg hlogX_pos.le hlg2.le
    linarith only [hL, h_mul, hnat, h3, h_div_nn, hlogX_pos]
  have hlog2_1 : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 X + 2 : ℕ) : ℝ) := by
    push_cast; linarith only []
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by
    have h1_fl : 1 ≤ z₀ := Nat.le_floor (Real.one_le_rpow hX_ge1 hcz.le)
    exact_mod_cast h1_fl
  have hz₀_inv : (H : ℝ) / (z₀ : ℝ) ≤ 2 * (H : ℝ) * (X : ℝ) ^ (-c_z) := by
    have h1 : (H : ℝ) / (z₀ : ℝ) ≤ (H : ℝ) / ((1 / 2 : ℝ) * (X : ℝ) ^ c_z) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos hX_pos _)) hhalf_z₀
    refine h1.trans_eq ?_
    rw [Real.rpow_neg hX_pos.le]; ring
  have hz_le : (z : ℝ) ≤ (X : ℝ) ^ (585 / 4000 : ℝ) := by
    have h1 : (z : ℝ) ≤ ((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    rw [← Real.rpow_mul hX_pos.le] at h1
    exact h1.trans_eq (by congr 1; norm_num)
  have h2_rpow : ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ)) ^ 5 =
      2 ^ (5 * (c_z / 12)) * (X : ℝ) ^ (5 * (c_z / 12) : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hX_pos.le, mul_pow]
    congr 1 <;> rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] <;> simp [mul_comm]
  have hlogX_1 : Real.log (X : ℝ) ≤ 1 + Real.log (X : ℝ) := by linarith only []
  have hlog2_nn : 0 ≤ (1 + 2 / Real.log 2) * (1 + Real.log (X : ℝ)) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 ≤ Real.log (X : ℝ) := hlogX_pos.le
    positivity
  have h1L_nn : 0 ≤ 1 + Real.log (X : ℝ) := by linarith only [hlogX_pos]
  set L : ℝ := 1 + Real.log (X : ℝ)
  set K2 : ℝ := 1 + 2 / Real.log 2
  have hL_bd : L ≤ C_log * (X : ℝ) ^ ε := h1log_bd
  have hlogX_bd : Real.log (X : ℝ) ≤ C_log * (X : ℝ) ^ ε := hlogX_1.trans hL_bd
  have hN2_bd : ((Nat.log 2 X + 2 : ℕ) : ℝ) ≤ K2 * L := hlog2_bd
  have hN1_bd : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ K2 * L := hlog2_1.trans hN2_bd
  have hBlow_le :
      B_low ≤ (C_box : ℝ) * C_bil * C_div2 * (K2 * L) ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) +
        (4 * (C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) * (H : ℝ) * (X : ℝ) ^ (5 * (c_z / 12) - c_z) +
          (C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * (X : ℝ) ^ (5 * (c_z / 12) + 585 / 4000 : ℝ) +
          4 * (C_box : ℝ) * L ^ 4 * (H : ℝ) * (X : ℝ) ^ (-c_z)) := by
    have h1l : (1 + Real.log 1 : ℝ) = 1 := by rw [Real.log_one]; norm_num
    have h2X_pow : ((C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5) =
        C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * (X : ℝ) ^ (5 * (c_z / 12) : ℝ) := by
      rw [mul_pow, h2_rpow]; ring
    have ht1 : ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) ≤
        C_bil * C_div2 * (K2 * L) ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) := by
      have hsq : ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 ≤ (K2 * L) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hN1_bd 2
      have hnn : 0 ≤ C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ) := by positivity
      calc ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ)
        = ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * (C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ)) := by ring
      _ ≤ (K2 * L) ^ 2 * (C_bil * C_div2 * (X : ℝ) ^ (498 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_right hsq hnn
      _ = C_bil * C_div2 * (K2 * L) ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) := by ring
    have ht2 : (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) ≤
        C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * 4 * (H : ℝ) * (X : ℝ) ^ (5 * (c_z / 12) - c_z) +
          C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * (X : ℝ) ^ (5 * (c_z / 12) + 585 / 4000 : ℝ) := by
      rw [h2X_pow]
      have hhz : 2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ) ≤
          4 * (H : ℝ) * (X : ℝ) ^ (-c_z) + (X : ℝ) ^ (585 / 4000 : ℝ) := by
        have h2hz : 2 * (H : ℝ) / (z₀ : ℝ) ≤ 4 * (H : ℝ) * (X : ℝ) ^ (-c_z) := by
          rw [mul_div_assoc]; linarith only [hz₀_inv]
        linarith only [h2hz, hz_le]
      have hnn : 0 ≤ C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * (X : ℝ) ^ (5 * (c_z / 12) : ℝ) := by
        positivity
      have hr1 : (X : ℝ) ^ (5 * (c_z / 12) : ℝ) * (X : ℝ) ^ (-c_z) = (X : ℝ) ^ (5 * (c_z / 12) - c_z) := by
        rw [← Real.rpow_add hX_pos, sub_eq_add_neg]
      have hr2 : (X : ℝ) ^ (5 * (c_z / 12) : ℝ) * (X : ℝ) ^ (585 / 4000 : ℝ) =
          (X : ℝ) ^ (5 * (c_z / 12) + 585 / 4000 : ℝ) := by
        rw [← Real.rpow_add hX_pos]
      calc _ ≤ C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * (X : ℝ) ^ (5 * (c_z / 12) : ℝ) *
              (4 * (H : ℝ) * (X : ℝ) ^ (-c_z) + (X : ℝ) ^ (585 / 4000 : ℝ)) :=
            mul_le_mul_of_nonneg_left hhz hnn
        _ = C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * 4 * (H : ℝ) *
              ((X : ℝ) ^ (5 * (c_z / 12) : ℝ) * (X : ℝ) ^ (-c_z)) +
            C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) *
              ((X : ℝ) ^ (5 * (c_z / 12) : ℝ) * (X : ℝ) ^ (585 / 4000 : ℝ)) := by ring
        _ = _ := by rw [hr1, hr2]
    have ht3 : (1 + Real.log (X : ℝ)) * (1 + Real.log 1) * (1 + Real.log (X : ℝ)) *
          ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2) ≤
        4 * L ^ 4 * (H : ℝ) * (X : ℝ) ^ (-c_z) := by
      rw [h1l]
      have h2hz : 2 * (H : ℝ) / (z₀ : ℝ) ≤ 4 * (H : ℝ) * (X : ℝ) ^ (-c_z) := by
        rw [mul_div_assoc]; linarith only [hz₀_inv]
      calc L * 1 * L * ((2 * (H : ℝ) / (z₀ : ℝ)) * L ^ 2)
        = L ^ 4 * (2 * (H : ℝ) / (z₀ : ℝ)) := by ring
      _ ≤ L ^ 4 * (4 * (H : ℝ) * (X : ℝ) ^ (-c_z)) := mul_le_mul_of_nonneg_left h2hz (pow_nonneg h1L_nn 4)
      _ = 4 * L ^ 4 * (H : ℝ) * (X : ℝ) ^ (-c_z) := by ring
    have hpow2_eq : (4 : ℝ) * (2 : ℝ) ^ (5 * (c_z / 12) + 1) = (2 : ℝ) ^ (5 * (c_z / 12)) * 8 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have h4_le_8 : C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * 4 * (H : ℝ) * (X : ℝ) ^ (5 * (c_z / 12) - c_z) ≤
        4 * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) * (H : ℝ) * (X : ℝ) ^ (5 * (c_z / 12) - c_z) := by
      rw [show (4 : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) = C_div5 ^ 5 * (4 * 2 ^ (5 * (c_z / 12) + 1)) by ring,
        hpow2_eq]
      have hnn : 0 ≤ C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * (H : ℝ) * (X : ℝ) ^ (5 * (c_z / 12) - c_z) := by
        positivity
      linarith only [hnn]
    dsimp [B_low]
    calc (C_box : ℝ) * _
      ≤ (C_box : ℝ) * (C_bil * C_div2 * (K2 * L) ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) +
          ((4 * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) * (H : ℝ) * (X : ℝ) ^ (5 * (c_z / 12) - c_z) +
            C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * (X : ℝ) ^ (5 * (c_z / 12) + 585 / 4000 : ℝ)) +
            4 * L ^ 4 * (H : ℝ) * (X : ℝ) ^ (-c_z))) := by
          exact mul_le_mul_of_nonneg_left (add_le_add ht1 (add_le_add (ht2.trans (add_le_add h4_le_8 le_rfl)) ht3))
            (Nat.cast_nonneg _)
      _ = _ := by ring
  have hBcross_le :
      B_cross ≤ (C_box : ℝ) * C_cr * C_w ^ 4 * (K2 * L) ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
        (4 * (C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) *
            (K2 * L) ^ 2 * L * (H : ℝ) * (X : ℝ) ^ (6 * (c_z / 12) - c_z) +
          (C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) *
            (K2 * L) ^ 2 * L * (X : ℝ) ^ (6 * (c_z / 12) + 585 / 4000 : ℝ) +
          4 * (C_box : ℝ) * (max 1 C_div5) * (K2 * L) ^ 2 * L ^ 6 * (H : ℝ) * (X : ℝ) ^ (c_z / 12 - c_z)) := by
    have h2X_pow : ((C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5) =
        C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * (X : ℝ) ^ (5 * (c_z / 12) : ℝ) := by
      rw [mul_pow, h2_rpow]; ring
    have ht1 : ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) ≤
        C_cr * C_w ^ 4 * (K2 * L) ^ 2 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by
      have hsq : ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 ≤ (K2 * L) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hN1_bd 2
      have hnn : 0 ≤ C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by positivity
      calc ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ)
        = ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * (C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ)) := by ring
      _ ≤ (K2 * L) ^ 2 * (C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ)) :=
            mul_le_mul_of_nonneg_right hsq hnn
      _ = C_cr * C_w ^ 4 * (K2 * L) ^ 2 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by ring
    have ht2 : W_ab * (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) ≤
        (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * 4 * L * (H : ℝ) * (X : ℝ) ^ (6 * (c_z / 12) - c_z) +
          (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * L * (X : ℝ) ^ (6 * (c_z / 12) + 585 / 4000 : ℝ) := by
      dsimp [W_ab]; rw [h2X_pow]
      have hhz : 2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ) ≤
          4 * (H : ℝ) * (X : ℝ) ^ (-c_z) + (X : ℝ) ^ (585 / 4000 : ℝ) := by
        have h2hz : 2 * (H : ℝ) / (z₀ : ℝ) ≤ 4 * (H : ℝ) * (X : ℝ) ^ (-c_z) := by
          rw [mul_div_assoc]; linarith only [hz₀_inv]
        linarith only [h2hz, hz_le]
      have hmax_nn : 0 ≤ max 1 C_div5 := le_trans zero_le_one (le_max_left _ _)
      have hnn : 0 ≤ (max 1 C_div5 * (X : ℝ) ^ (c_z / 12 : ℝ) * L) *
          (C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * (X : ℝ) ^ (5 * (c_z / 12) : ℝ)) := by
        positivity
      have hr1 : (X : ℝ) ^ (c_z / 12 : ℝ) * (X : ℝ) ^ (5 * (c_z / 12) : ℝ) = (X : ℝ) ^ (6 * (c_z / 12) : ℝ) := by
        rw [← Real.rpow_add hX_pos]; congr 1; ring
      have hr2 : (X : ℝ) ^ (6 * (c_z / 12) : ℝ) * (X : ℝ) ^ (-c_z) = (X : ℝ) ^ (6 * (c_z / 12) - c_z) := by
        rw [← Real.rpow_add hX_pos, sub_eq_add_neg]
      have hr3 : (X : ℝ) ^ (6 * (c_z / 12) : ℝ) * (X : ℝ) ^ (585 / 4000 : ℝ) =
          (X : ℝ) ^ (6 * (c_z / 12) + 585 / 4000 : ℝ) := by
        rw [← Real.rpow_add hX_pos]
      calc _ ≤ (max 1 C_div5 * (X : ℝ) ^ (c_z / 12 : ℝ) * L) *
              (C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * (X : ℝ) ^ (5 * (c_z / 12) : ℝ)) *
              (4 * (H : ℝ) * (X : ℝ) ^ (-c_z) + (X : ℝ) ^ (585 / 4000 : ℝ)) :=
            mul_le_mul_of_nonneg_left hhz hnn
        _ = (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * 4 * L * (H : ℝ) *
              ((X : ℝ) ^ (c_z / 12 : ℝ) * (X : ℝ) ^ (5 * (c_z / 12) : ℝ) * (X : ℝ) ^ (-c_z)) +
            (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * L *
              ((X : ℝ) ^ (c_z / 12 : ℝ) * (X : ℝ) ^ (5 * (c_z / 12) : ℝ) * (X : ℝ) ^ (585 / 4000 : ℝ)) := by ring
        _ = _ := by rw [hr1, hr2, hr3]
    have ht3 : W_ab * (1 + Real.log (X : ℝ)) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ)) ≤
        4 * (max 1 C_div5) * L ^ 6 * (H : ℝ) * (X : ℝ) ^ (c_z / 12 - c_z) := by
      dsimp [W_ab]
      have h2hz : 2 * (H : ℝ) / (z₀ : ℝ) ≤ 4 * (H : ℝ) * (X : ℝ) ^ (-c_z) := by
        rw [mul_div_assoc]; linarith only [hz₀_inv]
      have hmax_nn : 0 ≤ max 1 C_div5 := le_trans zero_le_one (le_max_left _ _)
      have hnn : 0 ≤ max 1 C_div5 * (X : ℝ) ^ (c_z / 12 : ℝ) * L * L ^ 5 := by positivity
      calc max 1 C_div5 * (X : ℝ) ^ (c_z / 12 : ℝ) * L * L ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ))
        ≤ max 1 C_div5 * (X : ℝ) ^ (c_z / 12 : ℝ) * L * L ^ 5 * (4 * (H : ℝ) * (X : ℝ) ^ (-c_z)) :=
            mul_le_mul_of_nonneg_left h2hz hnn
        _ = 4 * max 1 C_div5 * L ^ 6 * (H : ℝ) * ((X : ℝ) ^ (c_z / 12 : ℝ) * (X : ℝ) ^ (-c_z)) := by ring
        _ = _ := by rw [← Real.rpow_add hX_pos, sub_eq_add_neg]
    have hpow2_eq : (4 : ℝ) * (2 : ℝ) ^ (5 * (c_z / 12) + 1) = (2 : ℝ) ^ (5 * (c_z / 12)) * 8 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have h4_le_8 : max 1 C_div5 * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * 4 * L * (H : ℝ) *
          (X : ℝ) ^ (6 * (c_z / 12) - c_z) ≤
        4 * max 1 C_div5 * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) * L * (H : ℝ) *
          (X : ℝ) ^ (6 * (c_z / 12) - c_z) := by
      rw [show (4 : ℝ) * max 1 C_div5 * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) =
        max 1 C_div5 * C_div5 ^ 5 * (4 * 2 ^ (5 * (c_z / 12) + 1)) by ring, hpow2_eq]
      have hmax_nn : 0 ≤ max 1 C_div5 := le_trans zero_le_one (le_max_left _ _)
      have hnn : 0 ≤ max 1 C_div5 * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * L * (H : ℝ) *
          (X : ℝ) ^ (6 * (c_z / 12) - c_z) := by positivity
      linarith only [hnn]
    have hsq1 : ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 ≤ (K2 * L) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hN1_bd 2
    dsimp [B_cross]
    have hinner_nn : 0 ≤ C_cr * C_w ^ 4 * (K2 * L) ^ 2 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
        ((4 * max 1 C_div5 * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) * L * (H : ℝ) *
            (X : ℝ) ^ (6 * (c_z / 12) - c_z) +
          max 1 C_div5 * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * L * (X : ℝ) ^ (6 * (c_z / 12) + 585 / 4000 : ℝ)) +
          4 * max 1 C_div5 * L ^ 6 * (H : ℝ) * (X : ℝ) ^ (c_z / 12 - c_z)) := by
      have hmax_nn : 0 ≤ max 1 C_div5 := le_trans zero_le_one (le_max_left _ _)
      positivity
    calc ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * ((C_box : ℝ) * _)
      ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * ((C_box : ℝ) *
          (C_cr * C_w ^ 4 * (K2 * L) ^ 2 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
            ((4 * max 1 C_div5 * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) * L * (H : ℝ) *
                (X : ℝ) ^ (6 * (c_z / 12) - c_z) +
              max 1 C_div5 * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * L * (X : ℝ) ^ (6 * (c_z / 12) + 585 / 4000 : ℝ)) +
              4 * max 1 C_div5 * L ^ 6 * (H : ℝ) * (X : ℝ) ^ (c_z / 12 - c_z)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (add_le_add ht1 (add_le_add (ht2.trans (add_le_add h4_le_8 le_rfl)) ht3))
            (Nat.cast_nonneg _)) (sq_nonneg _)
      _ ≤ (K2 * L) ^ 2 * ((C_box : ℝ) * _) :=
            mul_le_mul_of_nonneg_right hsq1 (mul_nonneg (Nat.cast_nonneg _) hinner_nn)
      _ = _ := by ring
  -- Now compare exponents across all pieces to `(1/4 + 1/4) * X^(1/2) + (1/2) * H ≤ H`:
  have hK2_ge1 : 1 ≤ K2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [K2]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) this.le]
  have hL_ge1 : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hX_ge1]
  have hrp_498 : (X : ℝ) ^ (498 / 1000 : ℝ) ≤ (X : ℝ) ^ (4985 / 10000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have hrp_tI : (X : ℝ) ^ (1 / 2000 : ℝ) * (X : ℝ) ^ (498 / 1000 : ℝ) = (X : ℝ) ^ (4985 / 10000 : ℝ) := by
    rw [← Real.rpow_add hX_pos]; congr 1; norm_num
  have hrp_215 : ((X : ℝ) ^ (215 / 1000 : ℝ) + 1) * (X : ℝ) ^ (2135 / 10000 : ℝ) ≤
      2 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
    calc ((X : ℝ) ^ (215 / 1000 : ℝ) + 1) * (X : ℝ) ^ (2135 / 10000 : ℝ)
      ≤ (2 * (X : ℝ) ^ (215 / 1000 : ℝ)) * (X : ℝ) ^ (2135 / 10000 : ℝ) := by gcongr; linarith
      _ = 2 * (X : ℝ) ^ (4285 / 10000 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hX_pos]; congr 2; norm_num
      _ ≤ 2 * (X : ℝ) ^ (4985 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)) (by norm_num)
  have hrp_2135 : (X : ℝ) ^ (2135 / 10000 : ℝ) ≤ (X : ℝ) ^ (4985 / 10000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have hrp_z1 : (X : ℝ) ^ (5 * (c_z / 12) + 585 / 4000 : ℝ) ≤
      (X : ℝ) ^ (1465 / 10000 + 1 / 4000 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_
    linarith [hcz_le]
  have hrp_z2 : (X : ℝ) ^ (6 * (c_z / 12) + 585 / 4000 : ℝ) ≤
      (X : ℝ) ^ (1465 / 10000 + 1 / 4000 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_
    linarith [hcz_le]
  have hrp_cz1 : (X : ℝ) ^ (5 * (c_z / 12) - c_z) ≤ (X : ℝ) ^ (-(c_z / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
  have hrp_cz2 : (X : ℝ) ^ (-c_z) ≤ (X : ℝ) ^ (-(c_z / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
  have hrp_cz3 : (X : ℝ) ^ (6 * (c_z / 12) - c_z) = (X : ℝ) ^ (-(c_z / 2)) := by
    congr 1; ring
  have hrp_cz4 : (X : ℝ) ^ (c_z / 12 - c_z) ≤ (X : ℝ) ^ (-(c_z / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
  -- Put everything together using `L ≤ C_log * X^ε`, `Real.log X ≤ C_log * X^ε`, and `1 ≤ L, 1 ≤ K2, 1 ≤ C_log, 1 ≤ X^ε`:
  have hClog_ge1 : 1 ≤ C_log := by dsimp [C_log]; linarith only [div_nonneg zero_le_one hε.le]
  have hXε_ge1 : 1 ≤ (X : ℝ) ^ ε := Real.one_le_rpow hX_ge1 hε.le
  have hCL_ge1 : 1 ≤ C_log * (X : ℝ) ^ ε := one_le_mul_of_one_le_of_one_le hClog_ge1 hXε_ge1
  have hL_le_KL : L ≤ K2 * L := le_mul_of_one_le_left h1L_nn hK2_ge1
  have hN2_le : ((Nat.log 2 X + 2 : ℕ) : ℝ) ≤ K2 * L := hN2_bd
  have hlog2_sq : (Real.log (X : ℝ)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlogX_pos.le hlogX_1 2
  have hL_pow : ∀ m : ℕ, L ^ m ≤ C_log ^ m * (X : ℝ) ^ ((m : ℝ) * ε) := fun m ↦ by
    have h1 := pow_le_pow_left₀ h1L_nn hL_bd m
    have hpow : ((X : ℝ) ^ ε) ^ m = (X : ℝ) ^ ((m : ℝ) * ε) := by
      rw [← Real.rpow_natCast ((X : ℝ) ^ ε) m, ← Real.rpow_mul hX_pos.le, mul_comm]
    rw [mul_pow, hpow] at h1
    exact h1
  have hL_mono : ∀ {a b : ℕ}, a ≤ b → L ^ a ≤ L ^ b := fun h ↦ pow_le_pow_right₀ hL_ge1 h
  have hK_mono : ∀ {a b : ℕ}, a ≤ b → K2 ^ a ≤ K2 ^ b := fun h ↦ pow_le_pow_right₀ hK2_ge1 h
  have hA_term :
      ((Nat.log 2 X + 2 : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 2 *
          ((C_box : ℝ) * C_bil * C_div2 * (K2 * L) ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) +
            (4 * ((C_box : ℝ) * C_cr * C_w ^ 4 * (K2 * L) ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ)) +
              2 * ((C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ)) * C_tI * ((1 + 2000 : ℝ) * C_div2) *
                (X : ℝ) ^ (498 / 1000 : ℝ)) +
              B_single + B_prime)) ≤
        (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
    richert_final_A_bound hX_pos hX_ge1 hCbil hCtI hCcr hCdiv2 hCw hε hK2_ge1 hL_ge1
      h1L_nn hClog_ge1 hN1_bd hN2_le hlog2_sq hL_pow hrp_498 hrp_tI hrp_215 hrp_2135 hA_ev
  have hZ_term :
      ((Nat.log 2 X + 2 : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 2 *
          ((C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) * (X : ℝ) ^ (5 * (c_z / 12) + 585 / 4000 : ℝ) +
            4 * ((C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12)) *
              (K2 * L) ^ 2 * L * (X : ℝ) ^ (6 * (c_z / 12) + 585 / 4000 : ℝ))) ≤
        (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
    richert_final_Z_bound hX_pos hCdiv5 hK2_ge1 hL_ge1 h1L_nn hClog_ge1
      hN2_le hlog2_sq hL_pow hrp_z1 hrp_z2 hZ_ev
  have hH_term :
      ((Nat.log 2 X + 2 : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 2 *
          (4 * (C_box : ℝ) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) * (H : ℝ) * (X : ℝ) ^ (5 * (c_z / 12) - c_z) +
            4 * (C_box : ℝ) * L ^ 4 * (H : ℝ) * (X : ℝ) ^ (-c_z) +
            4 * (4 * (C_box : ℝ) * (max 1 C_div5) * C_div5 ^ 5 * 2 ^ (5 * (c_z / 12) + 1) *
                (K2 * L) ^ 2 * L * (H : ℝ) * (X : ℝ) ^ (6 * (c_z / 12) - c_z) +
              4 * (C_box : ℝ) * (max 1 C_div5) * (K2 * L) ^ 2 * L ^ 6 * (H : ℝ) * (X : ℝ) ^ (c_z / 12 - c_z))) ≤
        (1 / 2 : ℝ) * (H : ℝ) :=
    richert_final_H_bound hX_pos hCdiv5 hK2_ge1 hL_ge1 h1L_nn hClog_ge1
      hN2_le hlog2_sq hL_pow hrp_cz1 hrp_cz2 hrp_cz3 hrp_cz4 hH_ev
  have hsqrt_le_H : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (H : ℝ) := by
    have hlt := Nat.lt_floor_add_one (2 * Real.sqrt (X : ℝ))
    have h1 : 2 * (X : ℝ) ^ (1 / 2 : ℝ) = 2 * Real.sqrt (X : ℝ) := by rw [Real.sqrt_eq_rpow]
    have hlt' : 2 * Real.sqrt (X : ℝ) < (H : ℝ) := by dsimp [H]; push_cast; exact hlt
    linarith only [hlt', h1]
  have htot_mul :
      ((Nat.log 2 X + 2 : ℕ) : ℝ) * (B_low + (B_vaugh + B_single + B_prime)) *
          (Real.log (X : ℝ)) ^ 2 ≤ (H : ℝ) := by
    rw [mul_right_comm]
    exact richert_mul_sum_le (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (Nat.cast_nonneg H)
      (richert_combine_11 hBlow_le hBcross_le) hA_term hZ_term hH_term hsqrt_le_H
  exact (le_div_iff₀ (sq_pos_of_pos hlogX_pos)).mpr htot_mul

private lemma richert_high_prime_shell_bound
    {X₀_tI X₀_cr : ℕ} {C_tI C_cr : ℝ}
    (htI : ∀ (X : ℕ), X₀_tI ≤ X →
      ∀ (S_n : Finset ℕ) (B₁ B₂ : ℕ → ℕ) (c : ℕ → ℝ) (C_c : ℝ) (useLog : Bool),
        0 ≤ C_c →
        (∀ n ∈ S_n, 1 ≤ n ∧ (n : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ) ∧
          |c n| ≤ C_c * (X : ℝ) ^ (1 / 1000 : ℝ) ∧
          (X : ℝ) ^ (372 / 1000 : ℝ) ≤ (B₁ n : ℝ) ∧ B₁ n ≤ B₂ n ∧ B₂ n ≤ 2 * B₁ n ∧
          (B₂ n : ℝ) ≤ (X : ℝ) ^ (430 / 1000 : ℝ) ∧
          (n : ℝ) * (B₁ n : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
        let w : ℕ → ℝ := fun b ↦ if useLog then Real.log (b : ℝ) else 1
        |∑ n ∈ S_n, c n *
            ∑ b ∈ Finset.Ico (B₁ n) (B₂ n),
              w b *
                ((((Finset.Ioc X (X + H)).filter (fun k ↦ n * b ∣ k)).card : ℝ) -
                  (H : ℝ) / ((n * b : ℕ) : ℝ))| ≤
          C_tI * C_c * (X : ℝ) ^ (498 / 1000 : ℝ))
    (hcross : ∀ (X : ℕ), X₀_cr ≤ X →
      ∀ (P P' A₁ A₂ B₁ B₂ D₁ D₂ : ℕ) (f_a f_b g₁ g₂ : ℕ → ℝ) (C_w : ℝ),
        1 ≤ P → P < P' → P' ≤ 2 * P →
        1 ≤ A₁ → A₁ ≤ A₂ → A₂ ≤ 2 * A₁ →
        1 ≤ B₁ → B₁ ≤ B₂ → B₂ ≤ 2 * B₁ →
        1 ≤ D₁ → 1 ≤ D₂ →
        (P : ℝ) / 4 ≤ (A₁ : ℝ) * (B₁ : ℝ) →
        (A₂ : ℝ) * (B₂ : ℝ) ≤ 4 * (P' : ℝ) →
        (B₂ : ℝ) * (2 * (D₁ : ℝ)) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) →
        (A₂ : ℝ) * (2 * (D₂ : ℝ)) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) →
        (A₁ : ℝ) * (B₁ : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ) →
        0 ≤ C_w →
        (∀ a ∈ Finset.Ico A₁ A₂, |f_a a| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ b ∈ Finset.Ico B₁ B₂, |f_b b| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ d₁ ∈ Finset.Ico D₁ (2 * D₁), |g₁ d₁| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        (∀ d₂ ∈ Finset.Ico D₂ (2 * D₂), |g₂ d₂| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
        |∑ a ∈ Finset.Ico A₁ A₂,
            ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P < a * b ∧ a * b ≤ P'),
              ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
                f_a a * f_b b * g₁ d₁ * g₂ d₂ *
                  ((((Finset.Ioc X (X + H)).filter (fun k ↦ a * b * d₁ * d₂ ∣ k)).card : ℝ) -
                    (H : ℝ) / ((a * b * d₁ * d₂ : ℕ) : ℝ))| ≤
          C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ))
    (hCtI_nn : 0 ≤ C_tI) (hCcr_nn : 0 ≤ C_cr)
    {η c_z : ℝ} (hη : 0 < η) (hcz : 0 < c_z)
    {C_div2 C_w C_div5 : ℝ} (hCdiv2 : 0 ≤ C_div2) (hCw1 : 1 ≤ C_w) (hCdiv5 : 0 ≤ C_div5)
    (hdiv2 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div2 * (k : ℝ) ^ (1 / 2000 : ℝ))
    (hdiv_4 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_w * (k : ℝ) ^ (1 / 4000 : ℝ))
    (hdiv_5 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div5 * (k : ℝ) ^ (c_z / 12 : ℝ))
    {C_box X P_lo P_hi : ℕ}
    (hX_tI : X₀_tI ≤ X) (hX_cr : X₀_cr ≤ X) (hX10 : 10 ≤ X)
    (hz₀2 : 2 ≤ ⌊(X : ℝ) ^ c_z⌋₊)
    (hz₀_z : ⌊(X : ℝ) ^ c_z⌋₊ ≤ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊)
    (hDlo1 : 1 ≤ ⌊(X : ℝ) ^ (5 / 10000 : ℝ)⌋₊)
    (hU1 : 1 ≤ ⌊(X : ℝ) ^ (95 / 1000 : ℝ)⌋₊)
    (hz3 : 3 ≤ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊)
    (hPlo_z : ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ≤ P_lo)
    (hPlo_hi : P_lo < P_hi) (hPhi_2 : P_hi ≤ 2 * P_lo)
    (hPhi_y : (P_hi : ℝ) ≤ ((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (100 / 137 : ℝ) + 1)
    (hcut_gt : (X : ℝ) ^ (372 / 1000 : ℝ) < (P_hi : ℝ))
    (hDP1 : 1 ≤ (X : ℝ) ^ (585 / 1000 : ℝ) / (2 * (P_lo : ℝ)))
    (hz₀_DP : (⌊(X : ℝ) ^ c_z⌋₊ : ℝ) ≤ (X : ℝ) ^ (585 / 1000 : ℝ) / (2 * (P_lo : ℝ)))
    (hUlo : 3 * (X : ℝ) ^ (95 / 1000 : ℝ) ≤ (X : ℝ) ^ (585 / 4000 : ℝ))
    (hP1tI : 2 * (X : ℝ) ^ (42701 / 100000 : ℝ) ≤ (X : ℝ) ^ (430 / 1000 : ℝ))
    (hDloDhi : 2 * (X : ℝ) ^ (5 / 10000 : ℝ) * (X : ℝ) ^ (585 / 1000 : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ))
    (hB2 : 4 * (X : ℝ) ^ (3725 / 10000 : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ))
    (hA2_1 : 8 * (X : ℝ) ^ (21355 / 100000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hA2_2 : 16 * (X : ℝ) ^ (2105 / 10000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hAB : 4 * (X : ℝ) ^ (5855 / 10000 : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ))
    (hy_fl_le : (⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (100 / 137 : ℝ)⌋₊ + 1 : ℝ) ≤ (X : ℝ) ^ (4271 / 10000 : ℝ))
    (hy_fl_X : ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (100 / 137 : ℝ)⌋₊ + 1 ≤ X)
    (hPhi_fl : P_hi ≤ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (100 / 137 : ℝ)⌋₊ + 1)
    (hlog_4000 : 1 + Real.log (X : ℝ) ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hlog_2000 : 1 + Real.log (X : ℝ) ≤ (1 + 2000 : ℝ) * (X : ℝ) ^ (1 / 2000 : ℝ))
    (hCbox_le : (expBoxCount ⌊(X : ℝ) ^ c_z⌋₊ ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ η + 2) ^
      (Nat.floor (Real.log ((X : ℝ) ^ (585 / 1000 : ℝ)) / Real.log (⌊(X : ℝ) ^ c_z⌋₊ : ℝ)) + 1) ≤ C_box) :
    let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
    let A : Finset ℕ := Finset.Ioc X (X + H)
    let D_lo : ℝ := (X : ℝ) ^ (5 / 10000 : ℝ)
    let D_hi : ℝ := (X : ℝ) ^ (585 / 1000 : ℝ)
    let z₀ : ℕ := ⌊(X : ℝ) ^ c_z⌋₊
    let z : ℕ := ⌊D_hi ^ (1 / 4 : ℝ)⌋₊
    let y : ℝ := D_hi ^ (100 / 137 : ℝ)
    let E : ℕ → ℝ := expBoxUpper z₀ z η
    let D_P : ℝ := D_hi / (2 * (P_lo : ℝ))
    let W_ab : ℝ := max 1 C_div5 * (X : ℝ) ^ (c_z / 12 : ℝ) * (1 + Real.log (X : ℝ))
    let B_cross : ℝ := ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * ((C_box : ℝ) *
      (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
        (W_ab * (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
          W_ab * (1 + Real.log (X : ℝ)) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ)))))
    let B_vaugh : ℝ := 2 * ((C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ)) * C_tI * ((1 + 2000 : ℝ) * C_div2) *
      (X : ℝ) ^ (498 / 1000 : ℝ)) + 4 * B_cross
    let B_prime : ℝ := ((X : ℝ) ^ (215 / 1000 : ℝ) + 1) * ((Nat.log 2 X + 1 : ℕ) : ℝ) *
      (X : ℝ) ^ (2135 / 10000 : ℝ)
    let B_single : ℝ := (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (2135 / 10000 : ℝ)
    |∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
        (1 - Real.log (p : ℝ) / Real.log y) *
          ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
            (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
              ((((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ) -
                (H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ)))| ≤
      B_vaugh + B_single + B_prime := by
  intro H A D_lo D_hi z₀ z y E D_P W_ab B_cross B_vaugh B_prime B_single
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hDhi_14 : D_hi ^ (1 / 4 : ℝ) = (X : ℝ) ^ (585 / 4000 : ℝ) := by
    dsimp [D_hi]; rw [← Real.rpow_mul hX_pos.le]; congr 1; norm_num
  have hy_rpow : y = (X : ℝ) ^ (585 / 1000 * (100 / 137) : ℝ) := by
    dsimp [y, D_hi]; rw [← Real.rpow_mul hX_pos.le]
  have hy_gt1 : 1 < y := by
    rw [hy_rpow]; exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < X)) (by norm_num)
  have h2Plo_gt : (X : ℝ) ^ (372 / 1000 : ℝ) < 2 * (P_lo : ℝ) :=
    hcut_gt.trans_le (by exact_mod_cast hPhi_2)
  have hDP_le : D_P ≤ (X : ℝ) ^ (213 / 1000 : ℝ) := by
    dsimp [D_P, D_hi]
    calc (X : ℝ) ^ (585 / 1000 : ℝ) / (2 * (P_lo : ℝ))
      ≤ (X : ℝ) ^ (585 / 1000 : ℝ) / (X : ℝ) ^ (372 / 1000 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h2Plo_gt.le
      _ = (X : ℝ) ^ (213 / 1000 : ℝ) := by rw [← Real.rpow_sub hX_pos]; congr 1; norm_num
  have hDP_Dhi : D_P ≤ D_hi :=
    div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ 2 * P_lo))
  have hDloDP_le : (⌊D_lo⌋₊ : ℝ) * (⌊D_P⌋₊ : ℝ) ≤ (X : ℝ) ^ (2135 / 10000 : ℝ) := by
    have h1 : (⌊D_lo⌋₊ : ℝ) ≤ D_lo := Nat.floor_le (by positivity)
    have h2 : (⌊D_P⌋₊ : ℝ) ≤ D_P := Nat.floor_le (by positivity)
    calc (⌊D_lo⌋₊ : ℝ) * (⌊D_P⌋₊ : ℝ)
      ≤ D_lo * (X : ℝ) ^ (213 / 1000 : ℝ) := mul_le_mul h1 (h2.trans hDP_le) (Nat.cast_nonneg _) (by positivity)
      _ = (X : ℝ) ^ (2135 / 10000 : ℝ) := by
            dsimp [D_lo]; rw [← Real.rpow_add hX_pos]; congr 1; norm_num
  have hPhi_le_rpow : (P_hi : ℝ) ≤ (X : ℝ) ^ (4271 / 10000 : ℝ) :=
    (by exact_mod_cast hPhi_fl : (P_hi : ℝ) ≤ (⌊y⌋₊ + 1 : ℝ)).trans hy_fl_le
  have hPhi_le_X : P_hi ≤ X := hPhi_fl.trans hy_fl_X
  have hprime_err := prime_to_vonMangoldt_shell_error (X := X) (H := H)
    (by omega : 3 ≤ P_lo) hPlo_hi hPhi_y
    (Real.one_le_rpow hX_ge1 (by norm_num : (0 : ℝ) ≤ 5 / 10000)) hDP1 hy_gt1
    (riUpperSet D_lo z₀) (riBoxRoughUpperSet D_P E z₀ z)
    (fun d hd ↦ by simp only [riUpperSet, Finset.mem_filter] at hd; exact hd.1)
    (fun d hd ↦ by
      simp only [riBoxRoughUpperSet, Finset.mem_filter, riBoxUpperSet] at hd; exact hd.1.1)
  have hprime_num :
      ((Nat.sqrt P_hi + 1 : ℕ) : ℝ) * ((Nat.log 2 P_hi + 1 : ℕ) : ℝ) *
          ((⌊D_lo⌋₊ : ℝ) * (⌊D_P⌋₊ : ℝ)) ≤ B_prime := by
    have hsq : (Nat.sqrt P_hi : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ) := by
      have h1 : (Nat.sqrt P_hi : ℝ) ^ 2 ≤ (P_hi : ℝ) := by
        rw [sq]; exact_mod_cast Nat.sqrt_le P_hi
      have h2 : (Nat.sqrt P_hi : ℝ) ^ 2 ≤ (X : ℝ) ^ (4271 / 10000 : ℝ) := h1.trans hPhi_le_rpow
      have h3 : ((Nat.sqrt P_hi : ℝ) ^ 2) ^ (1 / 2 : ℝ) ≤
          ((X : ℝ) ^ (4271 / 10000 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (sq_nonneg _) h2 (by norm_num)
      have hL : ((Nat.sqrt P_hi : ℝ) ^ 2) ^ (1 / 2 : ℝ) = (Nat.sqrt P_hi : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg _)]
      have hR : ((X : ℝ) ^ (4271 / 10000 : ℝ)) ^ (1 / 2 : ℝ) = (X : ℝ) ^ (4271 / 20000 : ℝ) := by
        rw [← Real.rpow_mul hX_pos.le]; congr 1; norm_num
      have h4 : (X : ℝ) ^ (4271 / 20000 : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      linarith only [h3, hL, hR, h4]
    have hlg : ((Nat.log 2 P_hi + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) :=
      by exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hPhi_le_X)
    dsimp [B_prime]
    have hsq1 : ((Nat.sqrt P_hi + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ) + 1 := by
      push_cast; linarith only [hsq]
    exact mul_le_mul (mul_le_mul hsq1 hlg (Nat.cast_nonneg _) (by positivity))
      hDloDP_le (by positivity) (by positivity)
  let S_lo := riUpperSet D_lo z₀
  let S_hi := riBoxRoughUpperSet D_P E z₀ z
  let Δ : ℕ → ℝ := fun m ↦ ((A.filter (fun n ↦ m ∣ n)).card : ℝ) - (H : ℝ) / (m : ℝ)
  let F : ℕ → ℝ := fun j ↦ ∑ d_lo ∈ S_lo, ∑ d_hi ∈ S_hi,
    (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) * Δ (j * d_lo * d_hi)
  let g : ℕ → ℝ := fun j ↦ (1 - Real.log (j : ℝ) / Real.log y) / Real.log (j : ℝ)
  let u : ℕ → ℝ := fun j ↦ ArithmeticFunction.vonMangoldt j * F j
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy_gt1
  have hlogPlo_ge1 : 1 ≤ Real.log (P_lo : ℝ) := by
    have h3 : (Real.exp 1 : ℝ) ≤ (P_lo : ℝ) := by
      have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      exact he.trans (by exact_mod_cast (by omega : 3 ≤ P_lo))
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (P_lo : ℝ) := Real.log_le_log (Real.exp_pos 1) h3
  have hBv_nn : 0 ≤ B_vaugh := by
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_ge1
    have hmax_nn : 0 ≤ max 1 C_div5 := le_trans zero_le_one (le_max_left _ _)
    have hz₀_nn : (0 : ℝ) ≤ (z₀ : ℝ) := Nat.cast_nonneg _
    have hWab_nn : 0 ≤ W_ab :=
      mul_nonneg (mul_nonneg hmax_nn (Real.rpow_nonneg hX_pos.le _))
        (add_nonneg zero_le_one hlogX_nn)
    have hBc_nn : 0 ≤ B_cross := by
      have h1 : 0 ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_cr * C_w ^ 4 *
          (X : ℝ) ^ (4985 / 10000 : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hCcr_nn)
          (pow_nonneg (zero_le_one.trans hCw1) 4)) (Real.rpow_nonneg hX_pos.le _)
      have h2 : 0 ≤ W_ab * (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 *
          (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) :=
        mul_nonneg (mul_nonneg hWab_nn (pow_nonneg (mul_nonneg hCdiv5
          (Real.rpow_nonneg (mul_nonneg (by norm_num) hX_pos.le) _)) 5))
          (add_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hz₀_nn)
            (Nat.cast_nonneg _))
      have h3 : 0 ≤ W_ab * (1 + Real.log (X : ℝ)) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ)) :=
        mul_nonneg (mul_nonneg hWab_nn (pow_nonneg (add_nonneg zero_le_one hlogX_nn) 5))
          (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hz₀_nn)
      exact mul_nonneg (sq_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg h1 (add_nonneg h2 h3)))
    have hvt_nn : 0 ≤ 2 * ((C_div2 * (X : ℝ) ^ (1 / 2000 : ℝ)) * C_tI *
        ((1 + 2000 : ℝ) * C_div2) * (X : ℝ) ^ (498 / 1000 : ℝ)) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg hCdiv2 (Real.rpow_nonneg hX_pos.le _)) hCtI_nn)
        (mul_nonneg (by norm_num) hCdiv2)) (Real.rpow_nonneg hX_pos.le _))
    exact add_nonneg hvt_nn (mul_nonneg (by norm_num) hBc_nn)
  have hu_bd : ∀ P' ∈ Finset.Icc (P_lo + 1) P_hi,
      |∑ j ∈ Finset.Ico P_lo P', u j| ≤ B_vaugh + B_single := by
    intro P' hP'
    have hP'_i := Finset.mem_Icc.mp hP'
    have hsingle_bd : ∀ m : ℕ, 1 ≤ m → m ≤ X → |u m| ≤ B_single := by
      intro m hm1 hmX
      have hLam : |ArithmeticFunction.vonMangoldt m| ≤ 1 + Real.log (X : ℝ) := by
        rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have h1 := ArithmeticFunction.vonMangoldt_le_log (n := m)
        have h2 : Real.log (m : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hmX)
        linarith only [h1, h2]
      have hFm : |F m| ≤ (⌊D_lo⌋₊ : ℝ) * (⌊D_P⌋₊ : ℝ) := by
        dsimp [F]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ d_lo ∈ S_lo, |∑ d_hi ∈ S_hi, _|
          ≤ ∑ d_lo ∈ S_lo, ∑ d_hi ∈ S_hi, (1 : ℝ) := by
              refine Finset.sum_le_sum fun d_lo hdlo ↦
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d_hi hdhi ↦ ?_)
              have hdlo1 : 1 ≤ d_lo := by
                simp only [S_lo, riUpperSet, Finset.mem_filter, Finset.mem_Icc] at hdlo; exact hdlo.1.1
              have hdhi1 : 1 ≤ d_hi := by
                simp only [S_hi, riBoxRoughUpperSet, Finset.mem_filter, riBoxUpperSet,
                  Finset.mem_Icc] at hdhi; exact hdhi.1.1.1
              have hμ1 : |(ArithmeticFunction.moebius d_lo : ℝ)| ≤ 1 := by
                rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d_lo)
              have hμ2 : |(ArithmeticFunction.moebius d_hi : ℝ)| ≤ 1 := by
                rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d_hi)
              have hΔ1 : |Δ (m * d_lo * d_hi)| ≤ 1 :=
                abs_disc_le_one X H (m * d_lo * d_hi) (Nat.mul_pos (Nat.mul_pos hm1 hdlo1) hdhi1)
              rw [abs_mul, abs_mul]
              calc |(ArithmeticFunction.moebius d_lo : ℝ)| * |(ArithmeticFunction.moebius d_hi : ℝ)| *
                    |Δ (m * d_lo * d_hi)|
                ≤ 1 * 1 * 1 := by gcongr
                _ = 1 := by ring
          _ = (S_lo.card : ℝ) * (S_hi.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (⌊D_lo⌋₊ : ℝ) * (⌊D_P⌋₊ : ℝ) := by
              have h1 : S_lo.card ≤ ⌊D_lo⌋₊ := by
                have hsub : S_lo ⊆ Finset.Icc 1 ⌊D_lo⌋₊ := fun d hd ↦ by
                  simp only [S_lo, riUpperSet, Finset.mem_filter] at hd; exact hd.1
                simpa using Finset.card_le_card hsub
              have h2 : S_hi.card ≤ ⌊D_P⌋₊ := by
                have hsub : S_hi ⊆ Finset.Icc 1 ⌊D_P⌋₊ := fun d hd ↦ by
                  simp only [S_hi, riBoxRoughUpperSet, Finset.mem_filter, riBoxUpperSet] at hd
                  exact hd.1.1
                simpa using Finset.card_le_card hsub
              exact mul_le_mul (by exact_mod_cast h1) (by exact_mod_cast h2)
                (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      dsimp [u, B_single]
      rw [abs_mul]
      exact (mul_le_mul hLam (hFm.trans hDloDP_le) (abs_nonneg _) (by positivity))
    by_cases hP'_one : P' = P_lo + 1
    · rw [hP'_one, Nat.Ico_succ_singleton, Finset.sum_singleton]
      exact (hsingle_bd P_lo (by omega) (hPlo_hi.le.trans hPhi_le_X)).trans
        (le_add_of_nonneg_left hBv_nn)
    · have hP'_ge2 : P_lo + 2 ≤ P' := by omega
      set P'' := min P' (2 * P_lo - 1)
      have hP''_ge : P_lo + 2 ≤ P'' := by
        refine le_min hP'_ge2 ?_; omega
      set P₀ := P_lo - 1
      set P₁ := P'' - 1
      have hIco_split :
          (∑ j ∈ Finset.Ico P_lo P', u j) =
            (∑ j ∈ Finset.Ioc P₀ P₁, u j) + (if P' = 2 * P_lo then u (2 * P_lo - 1) else 0) := by
        have hIco_eq : Finset.Ico P_lo P'' = Finset.Ioc P₀ P₁ := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
        by_cases h2P : P' = 2 * P_lo
        · have hP''_eq : P'' = 2 * P_lo - 1 := min_eq_right (by omega)
          have hsplit_top : Finset.Ico P_lo P' = insert (2 * P_lo - 1) (Finset.Ico P_lo P'') := by
            ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
          have hnot : 2 * P_lo - 1 ∉ Finset.Ico P_lo P'' := by
            simp only [Finset.mem_Ico]; omega
          rw [hsplit_top, Finset.sum_insert hnot, hIco_eq, ite_eq_left h2P, add_comm]
        · have hP''_eq : P'' = P' := min_eq_left (by omega)
          have hIco_eq' : Finset.Ico P_lo P' = Finset.Ioc P₀ P₁ := by
            rw [← hP''_eq]; exact hIco_eq
          rw [hIco_eq', ite_eq_right h2P, add_zero]
      rw [hIco_split]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · have hP0 : 1 ≤ P₀ := by omega
        have hP01 : P₀ < P₁ := by omega
        have hP1_2 : P₁ ≤ 2 * P₀ := by omega
        have hP0_z : ⌊(X : ℝ) ^ (95 / 1000 : ℝ)⌋₊ ≤ P₀ := by
          have hfl : (⌊(X : ℝ) ^ (95 / 1000 : ℝ)⌋₊ : ℝ) ≤ (X : ℝ) ^ (95 / 1000 : ℝ) :=
            Nat.floor_le (by positivity)
          have hz_gt : (X : ℝ) ^ (585 / 4000 : ℝ) < (z : ℝ) + 1 := by
            have hlt := Nat.lt_floor_add_one (D_hi ^ (1 / 4 : ℝ))
            dsimp [z]; rw [← hDhi_14]; exact hlt
          have h2 : (X : ℝ) ^ (95 / 1000 : ℝ) ≤ (X : ℝ) ^ (585 / 4000 : ℝ) - 2 := by
            have h_1 : (1 : ℝ) ≤ (X : ℝ) ^ (95 / 1000 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
            linarith only [hUlo, h_1]
          have h3 : (⌊(X : ℝ) ^ (95 / 1000 : ℝ)⌋₊ : ℝ) < (z : ℝ) := by
            linarith only [hfl, hz_gt, h2]
          have h4 : ⌊(X : ℝ) ^ (95 / 1000 : ℝ)⌋₊ < ⌊((X : ℝ) ^ (585 / 1000 : ℝ)) ^ (1 / 4 : ℝ)⌋₊ :=
            by exact_mod_cast h3
          omega
        have hP1_y : (P₁ : ℝ) ≤ y := by
          have h1 : P₁ ≤ ⌊y⌋₊ := by
            have : P'' ≤ P' := min_le_left _ _
            have : P' ≤ P_hi := hP'_i.2
            have : P_hi ≤ ⌊y⌋₊ + 1 := hPhi_fl
            omega
          exact (by exact_mod_cast h1 : (P₁ : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
        have hDP_P1 : D_P * (P₁ : ℝ) ≤ D_hi := by
          dsimp [D_P]
          rw [div_mul_eq_mul_div,
            div_le_iff₀ (by exact_mod_cast (by omega : 0 < 2 * P_lo) : (0 : ℝ) < 2 * (P_lo : ℝ))]
          have h2 : (P₁ : ℝ) ≤ 2 * (P_lo : ℝ) := by exact_mod_cast (by omega : P₁ ≤ 2 * P_lo)
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
        have hP1_hi_tI : (P₁ : ℝ) + 1 ≤ (X : ℝ) ^ (430 / 1000 : ℝ) := by
          have h1 : (P₁ : ℝ) ≤ (X : ℝ) ^ (42701 / 100000 : ℝ) := by
            have h_eq : y = (X : ℝ) ^ ((585 / 1000 : ℝ) * (100 / 137 : ℝ)) := hy_rpow
            exact hP1_y.trans (h_eq ▸ Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
          have h2 : (1 : ℝ) ≤ (X : ℝ) ^ (42701 / 100000 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
          linarith only [h1, h2, hP1tI]
        have hU_sq_hi : 2 * (X : ℝ) ^ (190 / 1000 : ℝ) ≤ 4 * (X : ℝ) ^ (21355 / 100000 : ℝ) := by
          have h1 : (X : ℝ) ^ (190 / 1000 : ℝ) ≤ (X : ℝ) ^ (21355 / 100000 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
          have h40 : 0 ≤ (X : ℝ) ^ (21355 / 100000 : ℝ) := Real.rpow_nonneg hX_pos.le _
          linarith only [h1, h40]
        have hU_sqrt_hi : 2 * (X : ℝ) ^ (42701 / 100000 / 2 : ℝ) ≤
            4 * (X : ℝ) ^ (21355 / 100000 : ℝ) := by
          have h1 : (X : ℝ) ^ (42701 / 100000 / 2 : ℝ) ≤ (X : ℝ) ^ (21355 / 100000 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
          have h40 : 0 ≤ (X : ℝ) ^ (21355 / 100000 : ℝ) := Real.rpow_nonneg hX_pos.le _
          linarith only [h1, h40]
        have hU_div_hi : 2 * ((X : ℝ) ^ (42701 / 100000 : ℝ) / (X : ℝ) ^ (95 / 1000 : ℝ)) ≤
            2 * (X : ℝ) ^ (372 / 1000 : ℝ) := by
          have h1 : (X : ℝ) ^ (42701 / 100000 : ℝ) / (X : ℝ) ^ (95 / 1000 : ℝ) =
              (X : ℝ) ^ (33201 / 100000 : ℝ) := by
            rw [← Real.rpow_sub hX_pos]; congr 1; norm_num
          rw [h1]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
            (by norm_num)
        have hNmax_X : (X : ℝ) ^ (2135 / 10000 : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        exact vaughan_block_bound htI hcross hCcr_nn hη hcz hCdiv2 hCw1 hCdiv5
          hdiv2 hdiv_4 hdiv_5 hX_tI hX_cr hX10 hz₀2 hz₀_z hDlo1 hP0 hP01 hP1_2 hP0_z hP1_y
          hDP1 hz₀_DP hDP_Dhi hDP_P1 hU1 hU_sq_hi hU_sqrt_hi hU_div_hi hP1_hi_tI hDloDhi hNmax_X
          hB2 hA2_1 hA2_2 hAB hlog_4000 hlog_2000 hCbox_le
      · by_cases h2P : P' = 2 * P_lo
        · rw [ite_eq_left h2P]
          have hm_X : 2 * P_lo - 1 ≤ X := by omega
          exact hsingle_bd (2 * P_lo - 1) (by omega) hm_X
        · rw [ite_eq_right h2P, abs_zero]
          have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_ge1
          have hBs_nn : 0 ≤ B_single := by
            dsimp [B_single]
            exact mul_nonneg (add_nonneg zero_le_one hlogX_nn) (Real.rpow_nonneg hX_pos.le _)
          exact hBs_nn
  have habel := abs_abel_sum_Ico_le hPlo_hi g u (G := 1) (B := B_vaugh + B_single)
    (fun j hj1 hj2 ↦ by
      have hj_ge3 : 3 ≤ j := by omega
      have hlg_j : 0 < Real.log (j : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < j))
      have hlg_j1 : Real.log (j : ℝ) ≤ Real.log ((j + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < j)) (by exact_mod_cast (by omega : j ≤ j + 1))
      have hg_rew : ∀ n : ℕ, 0 < Real.log (n : ℝ) →
          g n = 1 / Real.log (n : ℝ) - 1 / Real.log y := fun n hn ↦ by
        dsimp [g]; field_simp [hn.ne', hlogy_pos.ne']
      rw [hg_rew (j + 1) (lt_of_lt_of_le hlg_j hlg_j1), hg_rew j hlg_j]
      linarith only [one_div_le_one_div_of_le hlg_j hlg_j1])
    (fun j hj ↦ by
      have hj_i := Finset.mem_Ico.mp hj
      have hj_y : (j : ℝ) ≤ y := by
        have h1 : j ≤ ⌊y⌋₊ := by
          have : P_hi ≤ ⌊y⌋₊ + 1 := hPhi_fl
          omega
        exact (by exact_mod_cast h1 : (j : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
      have hlg_j : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < j))
      have hlg_jy : Real.log (j : ℝ) ≤ Real.log y :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < j)) hj_y
      have hnum : 0 ≤ 1 - Real.log (j : ℝ) / Real.log y := by
        linarith only [(div_le_one hlogy_pos).mpr hlg_jy]
      exact div_nonneg hnum hlg_j.le)
    (by
      have hnum : 1 - Real.log (P_lo : ℝ) / Real.log y ≤ 1 := by
        have h1 : 0 ≤ Real.log (P_lo : ℝ) / Real.log y :=
          div_nonneg (zero_le_one.trans hlogPlo_ge1) hlogy_pos.le
        linarith only [h1]
      dsimp [g]
      exact (div_le_one (zero_lt_one.trans_le hlogPlo_ge1)).mpr (hnum.trans hlogPlo_ge1))
    hu_bd
  rw [one_mul] at habel
  let S_p := ∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
      (1 - Real.log (p : ℝ) / Real.log y) *
        ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
          (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
            ((((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ) -
              (H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ)))
  let S_k := ∑ j ∈ Finset.Ico P_lo P_hi, g j * u j
  have hperr : |S_p - S_k| ≤ ((Nat.sqrt P_hi + 1 : ℕ) : ℝ) * ((Nat.log 2 P_hi + 1 : ℕ) : ℝ) *
      ((⌊D_lo⌋₊ : ℝ) * (⌊D_P⌋₊ : ℝ)) := hprime_err
  have hsp_le : |S_p| ≤ |S_k| + ((Nat.sqrt P_hi + 1 : ℕ) : ℝ) * ((Nat.log 2 P_hi + 1 : ℕ) : ℝ) *
      ((⌊D_lo⌋₊ : ℝ) * (⌊D_P⌋₊ : ℝ)) := by
    have htri : |S_p| ≤ |S_p - S_k| + |S_k| := by
      calc |S_p| = |(S_p - S_k) + S_k| := by rw [sub_add_cancel]
        _ ≤ |S_p - S_k| + |S_k| := abs_add_le _ _
    linarith only [htri, hperr]
  exact hsp_le.trans (add_le_add habel hprime_num)

/-- **A2_04b3.2 (Richert Prime-Twisted Product-Sieve Remainder Bound at Level `D_hi = X^{0.585}`)**:
For any fixed `η ∈ (0, 1/100]` and `c_z ∈ (0, 1/4000]`, the dyadic-blocked Richert prime-twisted
upper-sieve discrepancy summed across all dyadic prime shells covering `[z, ⌊y⌋₊]` (`y = D_hi^{100/137}`)
is eventually `≤ H / (log X)^2`. -/
theorem eventually_richert_prime_twisted_discrepancy_level_point585
    {η c_z : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 100)
    (hcz : 0 < c_z) (hcz_le : c_z ≤ 1 / 4000) :
    ∀ᶠ X : ℕ in Filter.atTop,
      let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
      let A : Finset ℕ := Finset.Ioc X (X + H)
      let D_lo : ℝ := (X : ℝ) ^ (5 / 10000 : ℝ)
      let D_hi : ℝ := (X : ℝ) ^ (585 / 1000 : ℝ)
      let z₀ : ℕ := ⌊(X : ℝ) ^ c_z⌋₊
      let z : ℕ := ⌊D_hi ^ (1 / 4 : ℝ)⌋₊
      let y : ℝ := D_hi ^ (100 / 137 : ℝ)
      let E : ℕ → ℝ := expBoxUpper z₀ z η
      (∑ k ∈ Finset.range (Nat.log 2 (⌊y⌋₊ + 1) + 1),
        let P_lo : ℕ := max z (2 ^ k)
        let P_hi : ℕ := min (2 * 2 ^ k) (⌊y⌋₊ + 1)
        let D_P : ℝ := D_hi / (2 * (P_lo : ℝ))
        |∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
            (1 - Real.log (p : ℝ) / Real.log y) *
              ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
                (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                  ((((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ) -
                    (H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ)))|) ≤
        (H : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨X₀_bil, C_bil, _, hCbil_pos, hbil⟩ := exists_bilinear_discrepancy_level_point585
  obtain ⟨X₀_tI, C_tI, _, hCtI_pos, htI⟩ := exists_smooth_high_typeI_discrepancy_level_point585
  obtain ⟨X₀_cr, C_cr, _, hCcr_pos, hcross⟩ := exists_cross_interval_bilinear_discrepancy_level_point585
  obtain ⟨C_div2, hCdiv2_1, hdiv2⟩ :=
    card_divisors_le_const_mul_rpow_of_pos (ε := 1 / 2000) (by norm_num)
  obtain ⟨C_div4, hCdiv4_1, hdiv4⟩ :=
    card_divisors_le_const_mul_rpow_of_pos (ε := 1 / 4000) (by norm_num)
  obtain ⟨C_div5, hCdiv5_1, hdiv_5⟩ :=
    card_divisors_le_const_mul_rpow_of_pos (ε := c_z / 12) (div_pos hcz (by norm_num))
  obtain ⟨C_box, _, hCbox_ev⟩ := expBox_constants_bounded hη hcz hcz_le
  let C_div2_eff : ℝ := max (C_div2 * C_div2) C_div2
  have hCdiv2_eff_nn : 0 ≤ C_div2_eff := le_trans (le_trans zero_le_one hCdiv2_1) (le_max_right _ _)
  have hdiv2_eff : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div2_eff * (k : ℝ) ^ (1 / 2000 : ℝ) :=
    fun k hk ↦ (hdiv2 k hk).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hdiv_sq_eff : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ^ 2 ≤ C_div2_eff * (k : ℝ) ^ (1 / 1000 : ℝ) := by
    intro k hk
    have h1 := hdiv2 k hk
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hrp : ((k : ℝ) ^ (1 / 2000 : ℝ)) ^ 2 = (k : ℝ) ^ (1 / 1000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_nn]; congr 1; norm_num
    calc (k.divisors.card : ℝ) ^ 2
      ≤ (C_div2 * (k : ℝ) ^ (1 / 2000 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      _ = (C_div2 * C_div2) * (k : ℝ) ^ (1 / 1000 : ℝ) := by rw [mul_pow, hrp]; ring
      _ ≤ C_div2_eff * (k : ℝ) ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hk_nn _)
  let C_w : ℝ := max C_div4 (1 + 4000)
  have hCw1 : 1 ≤ C_w := le_trans (by norm_num) (le_max_right _ _)
  have hdiv_4 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_w * (k : ℝ) ^ (1 / 4000 : ℝ) :=
    fun k hk ↦ (hdiv4 k hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hX0_ev : ∀ᶠ X : ℕ in Filter.atTop, max (max X₀_bil X₀_tI) (max X₀_cr 10000) ≤ X :=
    Filter.eventually_ge_atTop _
  have hfinal_ev := richert_final_bound (C_box := C_box) hcz hcz_le hCbil_pos.le hCtI_pos.le
    hCcr_pos.le hCdiv2_eff_nn hCw1 (le_trans zero_le_one hCdiv5_1)
  have hMmax_ev : ∀ᶠ X : ℕ in Filter.atTop,
      2 * (X : ℝ) ^ (3735 / 10000 : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) := by
    simpa only [one_mul] using
      eventually_const_mul_rpow_le (A := 2) (B := 1) (by norm_num) (by norm_num)
  have hz_ge3_ev : ∀ᶠ X : ℕ in Filter.atTop, (4 : ℝ) ≤ (X : ℝ) ^ (585 / 4000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 585 / 4000)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  have hDP_y_ev : ∀ᶠ X : ℕ in Filter.atTop,
      4 * (X : ℝ) ^ (c_z + 4271 / 10000 : ℝ) ≤ (X : ℝ) ^ (585 / 1000 : ℝ) := by
    simpa only [one_mul] using
      eventually_const_mul_rpow_le (A := 4) (B := 1) (by norm_num) (by linarith)
  have hU_lo_ev : ∀ᶠ X : ℕ in Filter.atTop,
      3 * (X : ℝ) ^ (95 / 1000 : ℝ) ≤ (X : ℝ) ^ (585 / 4000 : ℝ) := by
    simpa only [one_mul] using
      eventually_const_mul_rpow_le (A := 3) (B := 1) (by norm_num) (by norm_num)
  have hP1_hi_tI_ev : ∀ᶠ X : ℕ in Filter.atTop,
      2 * (X : ℝ) ^ (42701 / 100000 : ℝ) ≤ (X : ℝ) ^ (430 / 1000 : ℝ) := by
    simpa only [one_mul] using
      eventually_const_mul_rpow_le (A := 2) (B := 1) (by norm_num) (by norm_num)
  have hDlo_Dhi_ev : ∀ᶠ X : ℕ in Filter.atTop,
      2 * (X : ℝ) ^ (5 / 10000 : ℝ) * (X : ℝ) ^ (585 / 1000 : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ) := by
    have h1 : ∀ᶠ X : ℕ in Filter.atTop, 2 * (X : ℝ) ^ (5855 / 10000 : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ) := by
      simpa only [one_mul] using
        eventually_const_mul_rpow_le (A := 2) (B := 1) (by norm_num) (by norm_num)
    filter_upwards [h1, Filter.eventually_ge_atTop 1] with X h1X hX1
    have hXp : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
    have hr : (X : ℝ) ^ (5 / 10000 : ℝ) * (X : ℝ) ^ (585 / 1000 : ℝ) = (X : ℝ) ^ (5855 / 10000 : ℝ) := by
      rw [← Real.rpow_add hXp]; congr 1; norm_num
    linarith [h1X, show 2 * (X : ℝ) ^ (5 / 10000 : ℝ) * (X : ℝ) ^ (585 / 1000 : ℝ) =
      2 * ((X : ℝ) ^ (5 / 10000 : ℝ) * (X : ℝ) ^ (585 / 1000 : ℝ)) by ring]
  have hB2_ev : ∀ᶠ X : ℕ in Filter.atTop,
      4 * (X : ℝ) ^ (3725 / 10000 : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) := by
    simpa only [one_mul] using
      eventually_const_mul_rpow_le (A := 4) (B := 1) (by norm_num) (by norm_num)
  have hA2_ev1 : ∀ᶠ X : ℕ in Filter.atTop,
      8 * (X : ℝ) ^ (21355 / 100000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) := by
    simpa only [one_mul] using
      eventually_const_mul_rpow_le (A := 8) (B := 1) (by norm_num) (by norm_num)
  have hA2_ev2 : ∀ᶠ X : ℕ in Filter.atTop,
      16 * (X : ℝ) ^ (2105 / 10000 : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) := by
    simpa only [one_mul] using
      eventually_const_mul_rpow_le (A := 16) (B := 1) (by norm_num) (by norm_num)
  have hAB_ev : ∀ᶠ X : ℕ in Filter.atTop,
      4 * (X : ℝ) ^ (5855 / 10000 : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ) := by
    simpa only [one_mul] using
      eventually_const_mul_rpow_le (A := 4) (B := 1) (by norm_num) (by norm_num)
  have hy_le_ev : ∀ᶠ X : ℕ in Filter.atTop,
      2 * (X : ℝ) ^ (585 / 1000 * (100 / 137) : ℝ) ≤ (X : ℝ) ^ (4271 / 10000 : ℝ) := by
    simpa only [one_mul] using
      eventually_const_mul_rpow_le (A := 2) (B := 1) (by norm_num) (by norm_num)
  filter_upwards [hX0_ev, hCbox_ev, hfinal_ev, hMmax_ev, hz_ge3_ev, hDP_y_ev, hU_lo_ev,
    hP1_hi_tI_ev, hDlo_Dhi_ev, hB2_ev, hA2_ev1, hA2_ev2, hAB_ev, hy_le_ev] with
    X hX0 hCbox hfinal hMmax h3z hDP_y hUlo hP1tI hDloDhi hB2 hA2_1 hA2_2 hAB hy_ev
  intro H A D_lo D_hi z₀ z y E
  have hX_bil : X₀_bil ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX0)
  have hX_tI : X₀_tI ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX0)
  have hX_cr : X₀_cr ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX0)
  have hX10000 : 10000 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX0)
  have hX10 : 10 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  rcases hCbox with ⟨hz₀2, hz₀_z, _, _, _, hCbox_le⟩
  have hDlo1 : 1 ≤ ⌊D_lo⌋₊ := Nat.le_floor (Real.one_le_rpow hX_ge1 (by norm_num))
  have hU1 : 1 ≤ ⌊(X : ℝ) ^ (95 / 1000 : ℝ)⌋₊ := Nat.le_floor (Real.one_le_rpow hX_ge1 (by norm_num))
  have hDhi_14 : D_hi ^ (1 / 4 : ℝ) = (X : ℝ) ^ (585 / 4000 : ℝ) := by
    dsimp [D_hi]; rw [← Real.rpow_mul hX_pos.le]; congr 1; norm_num
  have hz3 : 3 ≤ z := by
    have hlt := Nat.lt_floor_add_one (D_hi ^ (1 / 4 : ℝ))
    have hlt' : (X : ℝ) ^ (585 / 4000 : ℝ) < (z : ℝ) + 1 := by
      dsimp [z]; rw [← hDhi_14]; exact hlt
    have hgt : (3 : ℝ) < (z : ℝ) := by linarith only [hlt', h3z]
    exact_mod_cast hgt.le
  have hy_rpow : y = (X : ℝ) ^ (585 / 1000 * (100 / 137) : ℝ) := by
    dsimp [y, D_hi]; rw [← Real.rpow_mul hX_pos.le]
  have hy_gt1 : 1 < y := by
    rw [hy_rpow]; exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < X)) (by norm_num)
  have hy_add_le : y + 1 ≤ (X : ℝ) ^ (4271 / 10000 : ℝ) := by
    have h1 : (1 : ℝ) ≤ y := hy_gt1.le
    rw [hy_rpow] at h1 ⊢
    linarith [hy_ev]
  have hy_fl_le : (⌊y⌋₊ + 1 : ℝ) ≤ (X : ℝ) ^ (4271 / 10000 : ℝ) := by
    have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (zero_le_one.trans hy_gt1.le)
    linarith [hy_add_le]
  have hy_fl_X : ⌊y⌋₊ + 1 ≤ X := by
    have h1 : (⌊y⌋₊ + 1 : ℝ) ≤ (X : ℝ) := hy_fl_le.trans (by
      calc (X : ℝ) ^ (4271 / 10000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _)
    exact_mod_cast h1
  have hshells_le : ((Nat.log 2 (⌊y⌋₊ + 1) + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 X + 2 : ℕ) : ℝ) := by
    have h1 : Nat.log 2 (⌊y⌋₊ + 1) + 1 ≤ Nat.log 2 X + 2 :=
      (Nat.succ_le_succ (Nat.log_mono_right hy_fl_X)).trans (by omega)
    exact_mod_cast h1
  have hMmax1 : (X : ℝ) ^ (3735 / 10000 : ℝ) + 1 ≤ (X : ℝ) ^ (375 / 1000 : ℝ) := by
    have : (1 : ℝ) ≤ (X : ℝ) ^ (3735 / 10000 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
    linarith
  have hlog_4000 : 1 + Real.log (X : ℝ) ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ) := by
    have h1 := log_le_inv_mul_rpow_local hX_ge1 (by norm_num : (0 : ℝ) < 1 / 4000)
    have h2 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 4000 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
    have h3 : (1 + 1 / (1 / 4000 : ℝ) : ℝ) ≤ C_w := by
      have : (1 + 4000 : ℝ) ≤ C_w := le_max_right _ _
      linarith
    have h4 : 1 + Real.log (X : ℝ) ≤ (1 + 1 / (1 / 4000 : ℝ)) * (X : ℝ) ^ (1 / 4000 : ℝ) := by
      linarith [h1, h2]
    exact h4.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hX_pos.le _))
  have hlog_2000 : 1 + Real.log (X : ℝ) ≤ (1 + 2000 : ℝ) * (X : ℝ) ^ (1 / 2000 : ℝ) := by
    have h1 := log_le_inv_mul_rpow_local hX_ge1 (by norm_num : (0 : ℝ) < 1 / 2000)
    have h2 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2000 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
    linarith
  set W_ab : ℝ := max 1 C_div5 * (X : ℝ) ^ (c_z / 12 : ℝ) * (1 + Real.log (X : ℝ))
  set B_cross : ℝ := ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * ((C_box : ℝ) *
    (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_cr * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
      (W_ab * (C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
        W_ab * (1 + Real.log (X : ℝ)) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ)))))
  set B_low : ℝ := (C_box : ℝ) *
    (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * C_bil * C_div2_eff * (X : ℝ) ^ (498 / 1000 : ℝ) +
      ((C_div5 * ((2 * (X : ℝ)) ^ (c_z / 12 : ℝ))) ^ 5 * (2 * (H : ℝ) / (z₀ : ℝ) + (z : ℝ)) +
        (1 + Real.log (X : ℝ)) * (1 + Real.log 1) * (1 + Real.log (X : ℝ)) *
          ((2 * (H : ℝ) / (z₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2)))
  set B_vaugh : ℝ := 2 * ((C_div2_eff * (X : ℝ) ^ (1 / 2000 : ℝ)) * C_tI * ((1 + 2000 : ℝ) * C_div2_eff) *
    (X : ℝ) ^ (498 / 1000 : ℝ)) + 4 * B_cross
  set B_prime : ℝ := ((X : ℝ) ^ (215 / 1000 : ℝ) + 1) * ((Nat.log 2 X + 1 : ℕ) : ℝ) *
    (X : ℝ) ^ (2135 / 10000 : ℝ)
  set B_single : ℝ := (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (2135 / 10000 : ℝ)
  have hBshell_nn : 0 ≤ B_low + (B_vaugh + B_single + B_prime) := by
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_ge1
    have h1l : (1 + Real.log 1 : ℝ) = 1 := by rw [Real.log_one]; norm_num
    have hmax_nn : 0 ≤ max 1 C_div5 := le_trans zero_le_one (le_max_left _ _)
    have hWab_nn : 0 ≤ W_ab := by positivity
    have hBc_nn : 0 ≤ B_cross := by positivity
    have hBl_nn : 0 ≤ B_low := by
      dsimp [B_low]; rw [h1l]; positivity
    have hBv_nn : 0 ≤ B_vaugh := by positivity
    have hBs_nn : 0 ≤ B_single := by positivity
    have hBp_nn : 0 ≤ B_prime := by positivity
    exact add_nonneg hBl_nn (add_nonneg (add_nonneg hBv_nn hBs_nn) hBp_nn)
  have hshell_bd : ∀ k ∈ Finset.range (Nat.log 2 (⌊y⌋₊ + 1) + 1),
      (let P_lo : ℕ := max z (2 ^ k)
       let P_hi : ℕ := min (2 * 2 ^ k) (⌊y⌋₊ + 1)
       let D_P : ℝ := D_hi / (2 * (P_lo : ℝ))
       |∑ p ∈ P_hi.primesBelow \ P_lo.primesBelow,
           (1 - Real.log (p : ℝ) / Real.log y) *
             ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_P E z₀ z,
               (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
                 ((((A.filter (fun m ↦ p * d_lo * d_hi ∣ m)).card : ℝ) -
                   (H : ℝ) / ((p * d_lo * d_hi : ℕ) : ℝ)))|) ≤
        B_low + (B_vaugh + B_single + B_prime) := by
    intro k _
    dsimp only
    set P_lo : ℕ := max z (2 ^ k)
    set P_hi : ℕ := min (2 * 2 ^ k) (⌊y⌋₊ + 1)
    set D_P : ℝ := D_hi / (2 * (P_lo : ℝ))
    by_cases hne : P_hi ≤ P_lo
    · have hemp : P_hi.primesBelow \ P_lo.primesBelow = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        intro p hp
        have hp1 := Nat.mem_primesBelow.mp hp
        exact Nat.mem_primesBelow.mpr ⟨by omega, hp1.2⟩
      rw [hemp, Finset.sum_empty, abs_zero]
      exact hBshell_nn
    · have hPlo_hi : P_lo < P_hi := Nat.lt_of_not_le hne
      have hPlo_z : z ≤ P_lo := le_max_left _ _
      have hPhi_2 : P_hi ≤ 2 * P_lo := (min_le_left _ _).trans (Nat.mul_le_mul_left 2 (le_max_right _ _))
      have hPhi_y : (P_hi : ℝ) ≤ y + 1 := by
        have h1 : P_hi ≤ ⌊y⌋₊ + 1 := min_le_right _ _
        have h2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by positivity)
        have h3 : (P_hi : ℝ) ≤ (⌊y⌋₊ : ℝ) + 1 := by exact_mod_cast h1
        linarith only [h2, h3]
      have hPlo_pos : (0 : ℝ) < (P_lo : ℝ) := by exact_mod_cast (by omega : 0 < P_lo)
      have hz₀_DP : (z₀ : ℝ) ≤ D_P := by
        have hz₀_le_Xc : (z₀ : ℝ) ≤ (X : ℝ) ^ c_z := Nat.floor_le (by positivity)
        have hPlo_le_y : (P_lo : ℝ) ≤ (X : ℝ) ^ (4271 / 10000 : ℝ) := by
          have h1 : (P_lo : ℝ) ≤ (P_hi : ℝ) := by exact_mod_cast hPlo_hi.le
          have h2 : (P_hi : ℝ) ≤ (⌊y⌋₊ + 1 : ℝ) := by exact_mod_cast min_le_right (2 * 2 ^ k) (⌊y⌋₊ + 1)
          linarith only [h1, h2, hy_fl_le]
        have h2P_pos : (0 : ℝ) < 2 * (P_lo : ℝ) := by positivity
        dsimp [D_P, D_hi]
        rw [le_div_iff₀ h2P_pos]
        calc (z₀ : ℝ) * (2 * (P_lo : ℝ))
          ≤ (X : ℝ) ^ c_z * (2 * (X : ℝ) ^ (4271 / 10000 : ℝ)) := by gcongr
          _ = 2 * ((X : ℝ) ^ c_z * (X : ℝ) ^ (4271 / 10000 : ℝ)) := by ring
          _ ≤ 4 * (X : ℝ) ^ (c_z + 4271 / 10000 : ℝ) := by
                rw [← Real.rpow_add hX_pos]
                linarith only [Real.rpow_nonneg hX_pos.le (c_z + 4271 / 10000 : ℝ)]
          _ ≤ (X : ℝ) ^ (585 / 1000 : ℝ) := hDP_y
      have hDP1 : 1 ≤ D_P := (by exact_mod_cast (by omega : 1 ≤ z₀) : (1 : ℝ) ≤ (z₀ : ℝ)).trans hz₀_DP
      by_cases hcut : (P_hi : ℝ) ≤ (X : ℝ) ^ (372 / 1000 : ℝ)
      · have hlow := richert_low_prime_shell_bound hbil hη hcz hCdiv2_eff_nn
          (le_trans zero_le_one hCdiv5_1) hdiv_sq_eff hdiv_5 hX_bil hX10 hz₀2 hz₀_z hDlo1 hPlo_z
          hPlo_hi hPhi_2 hPhi_y hcut hDP1 hz₀_DP hMmax1 hCbox_le
        have hB_nn : 0 ≤ B_vaugh + B_single + B_prime := by
          have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_ge1
          have hmax_nn : 0 ≤ max 1 C_div5 := le_trans zero_le_one (le_max_left _ _)
          have hWab_nn : 0 ≤ W_ab := by positivity
          have hBc_nn : 0 ≤ B_cross := by positivity
          have hBv_nn : 0 ≤ B_vaugh := by positivity
          have hBs_nn : 0 ≤ B_single := by positivity
          have hBp_nn : 0 ≤ B_prime := by positivity
          exact add_nonneg (add_nonneg hBv_nn hBs_nn) hBp_nn
        exact hlow.trans (le_add_of_nonneg_right hB_nn)
      · have hcut_gt : (X : ℝ) ^ (372 / 1000 : ℝ) < (P_hi : ℝ) := lt_of_not_ge hcut
        have hPhi_fl : P_hi ≤ ⌊y⌋₊ + 1 := min_le_right _ _
        have hhigh := richert_high_prime_shell_bound htI hcross hCtI_pos.le hCcr_pos.le hη hcz
          hCdiv2_eff_nn hCw1 (le_trans zero_le_one hCdiv5_1) hdiv2_eff hdiv_4 hdiv_5
          hX_tI hX_cr hX10 hz₀2 hz₀_z hDlo1 hU1 hz3 hPlo_z hPlo_hi hPhi_2 hPhi_y hcut_gt
          hDP1 hz₀_DP hUlo hP1tI hDloDhi hB2 hA2_1 hA2_2 hAB hy_fl_le hy_fl_X hPhi_fl
          hlog_4000 hlog_2000 hCbox_le
        have hBlow_nn : 0 ≤ B_low := by
          have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_ge1
          have h1l : (1 + Real.log 1 : ℝ) = 1 := by rw [Real.log_one]; norm_num
          dsimp [B_low]; rw [h1l]; positivity
        exact hhigh.trans (le_add_of_nonneg_left hBlow_nn)
  refine (Finset.sum_le_sum hshell_bd).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ((Nat.log 2 (⌊y⌋₊ + 1) + 1 : ℕ) : ℝ) * (B_low + (B_vaugh + B_single + B_prime))
    ≤ ((Nat.log 2 X + 2 : ℕ) : ℝ) * (B_low + (B_vaugh + B_single + B_prime)) :=
        mul_le_mul_of_nonneg_right hshells_le hBshell_nn
    _ ≤ (H : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        exact hfinal

end Andrica
