import Andrica.JacksonFejerSawtoothMajorant
import Andrica.AsymVaughanAndDispersedTypeII
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Task `A2_04b1` — Bilinear Sawtooth Discrepancy, Fourier Log-Interval Separation & `T116.5` Dyadic Wrapper

Isolated Neon proof task (`Andrica/Tasks/A2_04b1_BilinearSawtoothAndDispersedWrapper.lean`).
Bridges `Andrica.JacksonFejerSawtoothMajorant` (`T92.2`) and `Andrica.AsymVaughanAndDispersedTypeII`
(`T116.5`) for the Track A2 `P₂` level-`D = X^{0.585}` bilinear remainder engine (`A2_04b`),
implementing three Gate 0 architectural fixes cleanly:

1. `abs_bilinear_interval_discrepancy_le_trig_sum` (`A2_04b1.1` — Signed Bilinear `T92.2` Wrapper):
   Splits arbitrary real bilinear weights `α(m) * β(r)` into 4 nonnegative combinations
   `α^±(m) * β^±(r)` and applies `T92.2` (`abs_sum_mul_fract_sub_half_le_trig_sum`) at `X + H` and `X`
   to bound the interval-divisibility discrepancy
   `|∑_{m ∈ S_m} ∑_{r ∈ S_r, P m r} α m * β r * (|Ioc ⌊X⌋₊ ⌊X + H⌋₊ ∩ (mr)ℕ| - H / (mr))|`
   directly by `400 * (∑ |α m| * |β r|) / J + 1200 * ∑_{h=1}^{2J} (1/h) * ∑_{4 sign combos, 2 endpoints} ‖∑_{m, r} α^± m * β^± r * e(h * Y / (m * r))‖`.
2. `abs_indicator_Ioc_mul_sub_fourier_le` (`A2_04b1.2` — Elementary 25-Line Separable Fourier Log-Interval Indicator):
   First proves the exact truncated sawtooth bound for `x ∈ (0, 1)` and `N ≥ 1`:
   `|(1/2 - x) - (1/π) ∑_{k=1}^N sin(2π k x) / k| ≤ 1 / (N * Real.sin (Real.pi * x))`
   via the 1-line Dirichlet-kernel derivative `g_N'(t) = -sin((2N+1)π t) / sin(π t)`, `g_N(1/2) = 0`,
   and one integration by parts on `[x, 1/2]`!
   Then deduces the exact separable real-valued approximation to `if P < a * b ∧ a * b ≤ P' then (1 : ℝ) else 0`
   for `1 ≤ P < P' ≤ 2 * P`, `a, b ≥ 1`, `P / 4 ≤ a * b ≤ 4 * P'`, with error
   `≤ 1 / (2 * N * |log((a*b)/(P + 1/2)) / 10|) + 1 / (2 * N * |log((a*b)/(P' + 1/2)) / 10|)` and
   each harmonic `k ∈ Icc 1 N` factored into real `sin`/`cos` of `log a` times real `cos`/`sin` of `log b`!
3. `sum_inv_h_norm_dispersed_typeII_le` (`A2_04b1.3` — `T116.5` `Q = min(2 H₀ R, Q_star)` Dyadic `h`-Wrapper):
   Wraps `norm_sum_dispersed_typeII_hyperbolic_all_pos_sq_le` (`T116.5`) with the Gate 0 fix
   `Q := min (2 * H₀ * R) Q_star` (automatically discharging `hQ_hi : Q ≤ 2 * H₀ * R` for every
   dyadic `H₀ ≥ 1`!), removes `H₀` identically by Cauchy–Schwarz + dyadic decomposition of
   `Finset.Icc 1 (2 * J)` (with `η h = 0` on the partial top block `h > 2 * J`), and delivers a
   single ready-to-use bound on `∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) * ‖∑ m, ∑ r, α m * β r * e(X * h / (m * r))‖`!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Finset

/-- Positive part `max x 0` and negative part `max (-x) 0` helper for bilinear splitting. -/
def signPart (s : Bool) (x : ℝ) : ℝ :=
  if s then max x 0 else max (-x) 0

/-- Truncated Fourier approximation to the shifted sawtooth `1/2 - x` on `(0, 1)`. -/
noncomputable def truncSawtooth (N : ℕ) (x : ℝ) : ℝ :=
  (1 / Real.pi) * ∑ k ∈ Finset.Icc 1 N, Real.sin (2 * Real.pi * (k : ℝ) * x) / (k : ℝ)

/-- Real-valued separable Fourier approximation to `1_{(P, P']}(a * b)` via `truncSawtooth`. -/
noncomputable def sepLogIntervalApprox (N : ℕ) (P P' : ℕ) (a b : ℕ) : ℝ :=
  Real.log (((P' : ℝ) + 1 / 2) / ((P : ℝ) + 1 / 2)) / 10 +
    truncSawtooth N (Real.log (((a : ℝ) * (b : ℝ)) / ((P : ℝ) + 1 / 2)) / 10) -
    truncSawtooth N (Real.log (((a : ℝ) * (b : ℝ)) / ((P' : ℝ) + 1 / 2)) / 10)

private lemma card_Ioc_floor_dvd_sub_eq {X H : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hX : 0 ≤ X) (hH : 0 ≤ H) :
    (((Finset.Ioc ⌊X⌋₊ ⌊X + H⌋₊).filter (d ∣ ·)).card : ℝ) - H / (d : ℝ) =
      (Int.fract (X / (d : ℝ)) - 1 / 2) - (Int.fract ((X + H) / (d : ℝ)) - 1 / 2) := by
  have hd_pos : 0 < d := by omega
  have hd_real : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hfl_div : ∀ Y : ℝ, 0 ≤ Y → ⌊Y⌋₊ / d = ⌊Y / (d : ℝ)⌋₊ := by
    intro Y hY
    apply le_antisymm
    · rw [Nat.le_floor_iff (div_nonneg hY hd_real.le)]
      have h1 : d * (⌊Y⌋₊ / d) ≤ ⌊Y⌋₊ := Nat.mul_div_le ⌊Y⌋₊ d
      have h2 : ((d * (⌊Y⌋₊ / d) : ℕ) : ℝ) ≤ Y :=
        (Nat.cast_le.mpr h1).trans (Nat.floor_le hY)
      rw [Nat.cast_mul] at h2
      exact (le_div_iff₀ hd_real).mpr (by linarith)
    · rw [Nat.le_div_iff_mul_le hd_pos, Nat.le_floor_iff hY]
      have h1 : (⌊Y / (d : ℝ)⌋₊ : ℝ) ≤ Y / (d : ℝ) :=
        Nat.floor_le (div_nonneg hY hd_real.le)
      rw [Nat.cast_mul]
      exact (le_div_iff₀ hd_real).mp h1
  have hbij :
      ((Finset.Ioc ⌊X⌋₊ ⌊X + H⌋₊).filter (d ∣ ·)).card =
        (Finset.Ioc ⌊X / (d : ℝ)⌋₊ ⌊(X + H) / (d : ℝ)⌋₊).card := by
    refine Finset.card_bij (fun n _ ↦ n / d) ?_ ?_ ?_
    · intro n hn
      have hn_filt := Finset.mem_filter.mp hn
      have hn_ioc := Finset.mem_Ioc.mp hn_filt.1
      have hmul_eq : d * (n / d) = n := Nat.mul_div_cancel' hn_filt.2
      have hlt : ⌊X / (d : ℝ)⌋₊ < n / d := by
        rw [← hfl_div X hX]
        by_contra hle
        have hle' : n / d ≤ ⌊X⌋₊ / d := Nat.le_of_not_lt hle
        have h1 : n ≤ d * (⌊X⌋₊ / d) := by
          calc
            n = d * (n / d) := hmul_eq.symm
            _ ≤ d * (⌊X⌋₊ / d) := Nat.mul_le_mul_left d hle'
        have h2 := h1.trans (Nat.mul_div_le ⌊X⌋₊ d)
        omega
      have hle : n / d ≤ ⌊(X + H) / (d : ℝ)⌋₊ := by
        rw [← hfl_div (X + H) (by linarith)]
        exact Nat.div_le_div_right hn_ioc.2
      exact Finset.mem_Ioc.mpr ⟨hlt, hle⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 : d ∣ n₁ := (Finset.mem_filter.mp hn₁).2
      have h2 : d ∣ n₂ := (Finset.mem_filter.mp hn₂).2
      calc
        n₁ = d * (n₁ / d) := (Nat.mul_div_cancel' h1).symm
        _ = d * (n₂ / d) := by rw [heq]
        _ = n₂ := Nat.mul_div_cancel' h2
    · intro k hk
      have hk_ioc := Finset.mem_Ioc.mp hk
      refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right d k⟩, ?_⟩
      · rw [← hfl_div X hX] at hk_ioc
        by_contra hle
        have hle' : d * k ≤ ⌊X⌋₊ := Nat.le_of_not_lt hle
        have hk_le : k ≤ ⌊X⌋₊ / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
        omega
      · rw [← hfl_div (X + H) (by linarith)] at hk_ioc
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hd_pos).mp hk_ioc.2
      · exact Nat.mul_div_cancel_left k hd_pos
  have hle_fl : ⌊X / (d : ℝ)⌋₊ ≤ ⌊(X + H) / (d : ℝ)⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hd_real.le)
  rw [hbij, Nat.card_Ioc, Nat.cast_sub hle_fl]
  have hcast_fl : ∀ Y : ℝ, 0 ≤ Y → (⌊Y⌋₊ : ℝ) = Y - Int.fract Y := by
    intro Y hY
    rw [Int.fract, ← Int.cast_natCast ⌊Y⌋₊, Int.natCast_floor_eq_floor hY]
    ring
  rw [hcast_fl (X / (d : ℝ)) (div_nonneg hX hd_real.le),
    hcast_fl ((X + H) / (d : ℝ)) (div_nonneg (by linarith) hd_real.le)]
  ring

private lemma signPart_nonneg (s : Bool) (x : ℝ) : 0 ≤ signPart s x := by
  cases s <;> simp [signPart]

private lemma signPart_sub_eq (x : ℝ) : signPart true x - signPart false x = x := by
  rcases le_total x 0 with h | h <;> simp [signPart, h]

private lemma signPart_add_eq_abs (x : ℝ) : signPart true x + signPart false x = |x| := by
  rcases le_total x 0 with h | h <;> simp [signPart, abs_of_nonneg, abs_of_nonpos, h]

private def boolSign (b : Bool) : ℝ := if b then 1 else -1

private lemma mul_eq_sum_signPart (x y : ℝ) :
    x * y = ∑ s ∈ ({true, false} : Finset Bool), ∑ t ∈ ({true, false} : Finset Bool),
      (boolSign s * boolSign t) * (signPart s x * signPart t y) := by
  have h1 : x = signPart true x - signPart false x := (signPart_sub_eq x).symm
  have h2 : y = signPart true y - signPart false y := (signPart_sub_eq y).symm
  simp only [Finset.sum_pair (by decide : true ≠ false), boolSign, ite_true, Bool.false_eq_true,
    ite_false]
  conv_lhs => rw [h1, h2]
  ring

private lemma sum_signPart_eq_abs_mul (x y : ℝ) :
    ∑ s ∈ ({true, false} : Finset Bool), ∑ t ∈ ({true, false} : Finset Bool),
      signPart s x * signPart t y = |x * y| := by
  simp only [Finset.sum_pair (by decide : true ≠ false)]
  have hx := signPart_add_eq_abs x
  have hy := signPart_add_eq_abs y
  rw [abs_mul, ← hx, ← hy]
  ring

/-- **A2_04b1.1 (Signed Bilinear Interval-Divisibility Discrepancy via `T92.2`)**:
Bounds the bilinear divisibility remainder on `Finset.Ioc ⌊X⌋₊ ⌊X + H⌋₊` directly in terms of
exponential sums with nonnegative separated weights `signPart s (α m)` and `signPart t (β r)`. -/
theorem abs_bilinear_interval_discrepancy_le_trig_sum
    (S_m S_r : Finset ℕ) (P_cond : ℕ → ℕ → Prop) [DecidableRel P_cond]
    (α β : ℕ → ℝ) {X H : ℝ} {J : ℕ}
    (hSm : ∀ m ∈ S_m, 1 ≤ m) (hSr : ∀ r ∈ S_r, 1 ≤ r)
    (hX : 0 ≤ X) (hH : 0 ≤ H) (hJ : 2 ≤ J) :
    |∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·),
        α m * β r *
          ((((Finset.Ioc ⌊X⌋₊ ⌊X + H⌋₊).filter (fun n ↦ m * r ∣ n)).card : ℝ) -
            H / ((m * r : ℕ) : ℝ))| ≤
      400 * ((∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·), |α m * β r|) / (J : ℝ)) +
        1200 * ∑ s ∈ ({true, false} : Finset Bool), ∑ t ∈ ({true, false} : Finset Bool),
          ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) *
              (‖∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·),
                  ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                    Andrica.Vendor.e ((h : ℝ) * ((X + H) / ((m * r : ℕ) : ℝ)))‖ +
               ‖∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·),
                  ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                    Andrica.Vendor.e ((h : ℝ) * (X / ((m * r : ℕ) : ℝ)))‖) := by
  set Pairs : Finset (ℕ × ℕ) := (S_m ×ˢ S_r).filter (fun p ↦ P_cond p.1 p.2)
  have hsum_pairs_R : ∀ F : ℕ → ℕ → ℝ,
      (∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·), F m r) = ∑ p ∈ Pairs, F p.1 p.2 := by
    intro F
    dsimp only [Pairs]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only
    rw [Finset.sum_filter]
  have hsum_pairs_C : ∀ F : ℕ → ℕ → ℂ,
      (∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·), F m r) = ∑ p ∈ Pairs, F p.1 p.2 := by
    intro F
    dsimp only [Pairs]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only
    rw [Finset.sum_filter]
  let D : ℕ → ℝ := fun d ↦
    (Int.fract (X / (d : ℝ)) - 1 / 2) - (Int.fract ((X + H) / (d : ℝ)) - 1 / 2)
  have hD_eq :
      (∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·),
          α m * β r *
            ((((Finset.Ioc ⌊X⌋₊ ⌊X + H⌋₊).filter (fun n ↦ m * r ∣ n)).card : ℝ) -
              H / ((m * r : ℕ) : ℝ))) =
        ∑ p ∈ Pairs, α p.1 * β p.2 * D (p.1 * p.2) := by
    rw [hsum_pairs_R]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_prod := (Finset.mem_filter.mp hp).1
    have hp_mem := Finset.mem_product.mp hp_prod
    have hmr : 1 ≤ p.1 * p.2 := Nat.mul_pos (hSm p.1 hp_mem.1) (hSr p.2 hp_mem.2)
    rw [card_Ioc_floor_dvd_sub_eq hmr hX hH]
  set Bools : Finset Bool := {true, false}
  have hsplit_st :
      (∑ p ∈ Pairs, α p.1 * β p.2 * D (p.1 * p.2)) =
        ∑ s ∈ Bools, ∑ t ∈ Bools, (boolSign s * boolSign t) *
          (∑ p ∈ Pairs, (signPart s (α p.1) * signPart t (β p.2)) * D (p.1 * p.2)) := by
    have hpt : ∀ p ∈ Pairs,
        α p.1 * β p.2 * D (p.1 * p.2) =
          ∑ s ∈ Bools, ∑ t ∈ Bools,
            (boolSign s * boolSign t) * (signPart s (α p.1) * signPart t (β p.2)) * D (p.1 * p.2) := by
      intro p _
      rw [mul_eq_sum_signPart (α p.1) (β p.2), Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have htri :
      |∑ p ∈ Pairs, α p.1 * β p.2 * D (p.1 * p.2)| ≤
        ∑ s ∈ Bools, ∑ t ∈ Bools,
          (|∑ p ∈ Pairs, (signPart s (α p.1) * signPart t (β p.2)) *
              (Int.fract ((X + H) / ((p.1 * p.2 : ℕ) : ℝ)) - 1 / 2)| +
           |∑ p ∈ Pairs, (signPart s (α p.1) * signPart t (β p.2)) *
              (Int.fract (X / ((p.1 * p.2 : ℕ) : ℝ)) - 1 / 2)|) := by
    rw [hsplit_st]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun s _ ↦ ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hsign_abs : |boolSign s * boolSign t| = 1 := by
      cases s <;> cases t <;> simp [boolSign]
    rw [abs_mul, hsign_abs, one_mul]
    have hsub_sum :
        (∑ p ∈ Pairs, (signPart s (α p.1) * signPart t (β p.2)) * D (p.1 * p.2)) =
          (∑ p ∈ Pairs, (signPart s (α p.1) * signPart t (β p.2)) *
              (Int.fract (X / ((p.1 * p.2 : ℕ) : ℝ)) - 1 / 2)) -
          (∑ p ∈ Pairs, (signPart s (α p.1) * signPart t (β p.2)) *
              (Int.fract ((X + H) / ((p.1 * p.2 : ℕ) : ℝ)) - 1 / 2)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp [D]
      ring
    rw [hsub_sum]
    calc
      |(∑ p ∈ Pairs, (signPart s (α p.1) * signPart t (β p.2)) *
            (Int.fract (X / ((p.1 * p.2 : ℕ) : ℝ)) - 1 / 2)) -
        (∑ p ∈ Pairs, (signPart s (α p.1) * signPart t (β p.2)) *
            (Int.fract ((X + H) / ((p.1 * p.2 : ℕ) : ℝ)) - 1 / 2))|
        ≤ |∑ p ∈ Pairs, (signPart s (α p.1) * signPart t (β p.2)) *
              (Int.fract (X / ((p.1 * p.2 : ℕ) : ℝ)) - 1 / 2)| +
          |∑ p ∈ Pairs, (signPart s (α p.1) * signPart t (β p.2)) *
              (Int.fract ((X + H) / ((p.1 * p.2 : ℕ) : ℝ)) - 1 / 2)| := abs_sub _ _
      _ = _ := add_comm _ _
  set K : Finset ℕ := Pairs.image (fun p ↦ p.1 * p.2)
  have hst_bound : ∀ s t : Bool,
      |∑ p ∈ Pairs, (signPart s (α p.1) * signPart t (β p.2)) *
          (Int.fract ((X + H) / ((p.1 * p.2 : ℕ) : ℝ)) - 1 / 2)| +
       |∑ p ∈ Pairs, (signPart s (α p.1) * signPart t (β p.2)) *
          (Int.fract (X / ((p.1 * p.2 : ℕ) : ℝ)) - 1 / 2)| ≤
        400 * ((∑ p ∈ Pairs, signPart s (α p.1) * signPart t (β p.2)) / (J : ℝ)) +
          1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) *
              (‖∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·),
                  ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                    Andrica.Vendor.e ((h : ℝ) * ((X + H) / ((m * r : ℕ) : ℝ)))‖ +
               ‖∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·),
                  ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                    Andrica.Vendor.e ((h : ℝ) * (X / ((m * r : ℕ) : ℝ)))‖) := by
    intro s t
    let W : ℕ → ℝ := fun k ↦
      ∑ p ∈ Pairs.filter (fun p ↦ p.1 * p.2 = k), signPart s (α p.1) * signPart t (β p.2)
    have hW_nn : ∀ k ∈ K, 0 ≤ W k := fun k _ ↦
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (signPart_nonneg s _) (signPart_nonneg t _)
    have hgroup_R : ∀ g : ℕ → ℝ,
        ∑ k ∈ K, W k * g k = ∑ p ∈ Pairs, (signPart s (α p.1) * signPart t (β p.2)) * g (p.1 * p.2) := by
      intro g
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Pairs) (t := K)
        (g := fun p ↦ p.1 * p.2) (fun p hp ↦ Finset.mem_image_of_mem _ hp)
        (fun p ↦ (signPart s (α p.1) * signPart t (β p.2)) * g (p.1 * p.2))
      rw [← hfib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [W]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    have hgroup_C : ∀ g : ℕ → ℂ,
        ∑ k ∈ K, (W k : ℂ) * g k =
          ∑ p ∈ Pairs, ((signPart s (α p.1) * signPart t (β p.2) : ℝ) : ℂ) * g (p.1 * p.2) := by
      intro g
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Pairs) (t := K)
        (g := fun p ↦ p.1 * p.2) (fun p hp ↦ Finset.mem_image_of_mem _ hp)
        (fun p ↦ ((signPart s (α p.1) * signPart t (β p.2) : ℝ) : ℂ) * g (p.1 * p.2))
      rw [← hfib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [W]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    have hW_sum : ∑ k ∈ K, W k = ∑ p ∈ Pairs, signPart s (α p.1) * signPart t (β p.2) := by
      simpa using hgroup_R (fun _ ↦ 1)
    have hXH := abs_sum_mul_fract_sub_half_le_trig_sum K W hW_nn
      (fun k ↦ (X + H) / (k : ℝ)) hJ
    have hX0 := abs_sum_mul_fract_sub_half_le_trig_sum K W hW_nn
      (fun k ↦ X / (k : ℝ)) hJ
    rw [hgroup_R (fun k ↦ Int.fract ((X + H) / (k : ℝ)) - 1 / 2), hW_sum] at hXH
    rw [hgroup_R (fun k ↦ Int.fract (X / (k : ℝ)) - 1 / 2), hW_sum] at hX0
    have htrig_XH : ∀ h : ℕ,
        ‖∑ k ∈ K, (W k : ℂ) * Andrica.Vendor.e ((h : ℝ) * ((X + H) / (k : ℝ)))‖ =
          ‖∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·),
              ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                Andrica.Vendor.e ((h : ℝ) * ((X + H) / ((m * r : ℕ) : ℝ)))‖ := by
      intro h
      rw [hgroup_C (fun k ↦ Andrica.Vendor.e ((h : ℝ) * ((X + H) / (k : ℝ)))), hsum_pairs_C]
    have htrig_X0 : ∀ h : ℕ,
        ‖∑ k ∈ K, (W k : ℂ) * Andrica.Vendor.e ((h : ℝ) * (X / (k : ℝ)))‖ =
          ‖∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·),
              ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                Andrica.Vendor.e ((h : ℝ) * (X / ((m * r : ℕ) : ℝ)))‖ := by
      intro h
      rw [hgroup_C (fun k ↦ Andrica.Vendor.e ((h : ℝ) * (X / (k : ℝ)))), hsum_pairs_C]
    simp_rw [htrig_XH] at hXH
    simp_rw [htrig_X0] at hX0
    have hsum_add :
        (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
          ‖∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·),
              ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                Andrica.Vendor.e ((h : ℝ) * ((X + H) / ((m * r : ℕ) : ℝ)))‖) +
        (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
          ‖∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·),
              ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                Andrica.Vendor.e ((h : ℝ) * (X / ((m * r : ℕ) : ℝ)))‖) =
          ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
            (‖∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·),
                ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                  Andrica.Vendor.e ((h : ℝ) * ((X + H) / ((m * r : ℕ) : ℝ)))‖ +
             ‖∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·),
                ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                  Andrica.Vendor.e ((h : ℝ) * (X / ((m * r : ℕ) : ℝ)))‖) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ by ring
    linarith [hXH, hX0, hsum_add]
  have hsum_st := Finset.sum_le_sum (s := Bools) fun s _ ↦
    Finset.sum_le_sum (s := Bools) fun t _ ↦ hst_bound s t
  have hmain_eq :
      (∑ s ∈ Bools, ∑ t ∈ Bools,
          400 * ((∑ p ∈ Pairs, signPart s (α p.1) * signPart t (β p.2)) / (J : ℝ))) =
        400 * ((∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·), |α m * β r|) / (J : ℝ)) := by
    simp only [← Finset.mul_sum, ← Finset.sum_div]
    have hswap :
        (∑ s ∈ Bools, ∑ t ∈ Bools, ∑ p ∈ Pairs, signPart s (α p.1) * signPart t (β p.2)) =
          ∑ p ∈ Pairs, ∑ s ∈ Bools, ∑ t ∈ Bools, signPart s (α p.1) * signPart t (β p.2) := by
      calc
        ∑ s ∈ Bools, ∑ t ∈ Bools, ∑ p ∈ Pairs, signPart s (α p.1) * signPart t (β p.2)
          = ∑ s ∈ Bools, ∑ p ∈ Pairs, ∑ t ∈ Bools, signPart s (α p.1) * signPart t (β p.2) := by
              refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p ∈ Pairs, ∑ s ∈ Bools, ∑ t ∈ Bools, signPart s (α p.1) * signPart t (β p.2) :=
              Finset.sum_comm
    rw [hswap]
    have hpt :
        (∑ p ∈ Pairs, ∑ s ∈ Bools, ∑ t ∈ Bools, signPart s (α p.1) * signPart t (β p.2)) =
          ∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·), |α m * β r| := by
      rw [hsum_pairs_R (fun m r ↦ |α m * β r|)]
      refine Finset.sum_congr rfl fun p _ ↦ sum_signPart_eq_abs_mul (α p.1) (β p.2)
    rw [hpt]
  rw [hD_eq]
  refine htri.trans (hsum_st.trans ?_)
  simp_rw [Finset.sum_add_distrib]
  rw [hmain_eq]
  refine add_le_add le_rfl ?_
  have h1200 :
      (∑ s ∈ Bools, ∑ t ∈ Bools,
          1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) *
              (‖∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·),
                  ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                    Andrica.Vendor.e ((h : ℝ) * ((X + H) / ((m * r : ℕ) : ℝ)))‖ +
               ‖∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·),
                  ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                    Andrica.Vendor.e ((h : ℝ) * (X / ((m * r : ℕ) : ℝ)))‖)) =
        1200 * ∑ s ∈ Bools, ∑ t ∈ Bools,
          ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) *
              (‖∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·),
                  ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                    Andrica.Vendor.e ((h : ℝ) * ((X + H) / ((m * r : ℕ) : ℝ)))‖ +
               ‖∑ m ∈ S_m, ∑ r ∈ S_r.filter (P_cond m ·),
                  ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                    Andrica.Vendor.e ((h : ℝ) * (X / ((m * r : ℕ) : ℝ)))‖) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
  exact h1200.le

private lemma truncSawtooth_half (N : ℕ) : truncSawtooth N (1 / 2) = 0 := by
  rw [truncSawtooth]
  have hzero : ∑ k ∈ Finset.Icc 1 N, Real.sin (2 * Real.pi * (k : ℝ) * (1 / 2)) / (k : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hsin : Real.sin (2 * Real.pi * (k : ℝ) * (1 / 2)) = 0 := by
      rw [show 2 * Real.pi * (k : ℝ) * (1 / 2) = (k : ℝ) * Real.pi by ring]
      exact Real.sin_nat_mul_pi k
    rw [hsin, zero_div]
  rw [hzero, mul_zero]

private lemma truncSawtooth_one_sub (N : ℕ) (x : ℝ) :
    (1 / 2 - (1 - x)) - truncSawtooth N (1 - x) = -((1 / 2 - x) - truncSawtooth N x) := by
  have hsum :
      truncSawtooth N (1 - x) = -truncSawtooth N x := by
    rw [truncSawtooth, truncSawtooth, ← mul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsin : Real.sin (2 * Real.pi * (k : ℝ) * (1 - x)) =
        -Real.sin (2 * Real.pi * (k : ℝ) * x) := by
      rw [show 2 * Real.pi * (k : ℝ) * (1 - x) = (k : ℝ) * (2 * Real.pi) - 2 * Real.pi * (k : ℝ) * x
        by ring]
      exact Real.sin_nat_mul_two_pi_sub _ k
    rw [hsin, neg_div]
  rw [hsum]
  ring

private lemma truncSawtooth_neg (N : ℕ) (x : ℝ) :
    truncSawtooth N (-x) = -truncSawtooth N x := by
  rw [truncSawtooth, truncSawtooth, ← mul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_neg, Real.sin_neg, neg_div]

private lemma sum_cos_dirichlet_identity (N : ℕ) (t : ℝ) :
    2 * Real.sin (Real.pi * t) * (∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (k : ℝ) * t)) =
      Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) - Real.sin (Real.pi * t) := by
  rw [Finset.mul_sum]
  have hterm : ∀ k : ℕ,
      2 * Real.sin (Real.pi * t) * Real.cos (2 * Real.pi * (k : ℝ) * t) =
        Real.sin ((2 * (k : ℝ) + 1) * Real.pi * t) - Real.sin ((2 * (k : ℝ) - 1) * Real.pi * t) := by
    intro k
    have h1 : Real.sin ((2 * (k : ℝ) + 1) * Real.pi * t) =
        Real.sin (2 * Real.pi * (k : ℝ) * t + Real.pi * t) := by
      congr 1; ring
    have h2 : Real.sin ((2 * (k : ℝ) - 1) * Real.pi * t) =
        Real.sin (2 * Real.pi * (k : ℝ) * t - Real.pi * t) := by
      congr 1; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  simp_rw [hterm]
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    push_cast
    ring

private lemma hasDerivAt_truncSawtooth_diff (N : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun s ↦ (1 / 2 - s) - truncSawtooth N s)
      (-Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 / 2 - s) (-1) t := (hasDerivAt_id t).const_sub (1 / 2)
  have hsum_deriv :
      HasDerivAt (fun s ↦ ∑ k ∈ Finset.Icc 1 N, Real.sin (2 * Real.pi * (k : ℝ) * s) / (k : ℝ))
        (∑ k ∈ Finset.Icc 1 N, 2 * Real.pi * Real.cos (2 * Real.pi * (k : ℝ) * t)) t := by
    refine HasDerivAt.fun_sum fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hmul : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (k : ℝ) * s) (2 * Real.pi * (k : ℝ)) t := by
      simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi * (k : ℝ))
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * s))
        (Real.cos (2 * Real.pi * (k : ℝ) * t) * (2 * Real.pi * (k : ℝ))) t :=
      (Real.hasDerivAt_sin _).comp t hmul
    convert hsin.div_const (k : ℝ) using 1
    field_simp [hk_pos.ne']
  have htrunc :
      HasDerivAt (truncSawtooth N)
        (2 * ∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (k : ℝ) * t)) t := by
    have h := hsum_deriv.const_mul (1 / Real.pi)
    change HasDerivAt (fun s ↦ 1 / Real.pi * ∑ k ∈ Finset.Icc 1 N, Real.sin (2 * Real.pi * (k : ℝ) * s) / (k : ℝ))
      (2 * ∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (k : ℝ) * t)) t
    convert h using 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [Real.pi_ne_zero]
  have hsin_pos : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0) (by nlinarith [Real.pi_pos])
  convert hlin.sub htrunc using 1
  rw [div_eq_iff hsin_pos.ne']
  linarith [sum_cos_dirichlet_identity N t]

private lemma two_mul_le_sin_pi_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    2 * t ≤ Real.sin (Real.pi * t) := by
  have hconc := strictConcaveOn_sin_Icc.concaveOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hhalf_mem : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have ha : 0 ≤ 1 - 2 * t := by linarith
  have hb : 0 ≤ 2 * t := by linarith
  have hab : (1 - 2 * t) + 2 * t = 1 := by ring
  have hineq := hconc.2 h0_mem hhalf_mem ha hb hab
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add, Real.sin_pi_div_two, mul_one] at hineq
  have harg : 2 * t * (Real.pi / 2) = Real.pi * t := by ring
  rwa [harg] at hineq

private lemma truncSawtooth_error_bound :
    ∀ (N : ℕ) (x : ℝ), 1 ≤ N → 0 < x → x < 1 →
      |(1 / 2 - x) - truncSawtooth N x| ≤ 1 / ((N : ℝ) * Real.sin (Real.pi * x)) := by
    have hhalf_case : ∀ (N : ℕ) (x : ℝ), 1 ≤ N → 0 < x → x ≤ 1 / 2 →
        |(1 / 2 - x) - truncSawtooth N x| ≤ 1 / ((N : ℝ) * Real.sin (Real.pi * x)) := by
      intro N x hN hx0 hx_half
      rcases eq_or_lt_of_le hx_half with rfl | hx_lt
      · have hzero : (1 / 2 - 1 / 2 : ℝ) - truncSawtooth N (1 / 2) = 0 := by
          rw [truncSawtooth_half]; ring
        rw [hzero, abs_zero]
        have hsin_pos : 0 < Real.sin (Real.pi * (1 / 2)) := by
          rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
          norm_num
        positivity
      · let g : ℝ → ℝ := fun s ↦ (1 / 2 - s) - truncSawtooth N s
        have hg_deriv : ∀ t ∈ Set.uIcc x (1 / 2),
            HasDerivAt g (-Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t)) t := by
          intro t ht
          rw [Set.uIcc_of_le hx_lt.le, Set.mem_Icc] at ht
          exact hasDerivAt_truncSawtooth_diff N (hx0.trans_le ht.1) (ht.2.trans_lt (by norm_num))
        have hg_cont : ContinuousOn
            (fun t ↦ -Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t))
            (Set.uIcc x (1 / 2)) := by
          refine ContinuousOn.div ?_ ?_ fun t ht ↦ ?_
          · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg.continuousOn
          · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
          · rw [Set.uIcc_of_le hx_lt.le, Set.mem_Icc] at ht
            have hsin_pos : 0 < Real.sin (Real.pi * t) :=
              Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hx0.trans_le ht.1))
                (by nlinarith [Real.pi_pos, ht.2])
            exact hsin_pos.ne'
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg_cont.intervalIntegrable
        have hghalf : g (1 / 2) = 0 := by dsimp [g]; rw [truncSawtooth_half]; ring
        have hgx_eq : g x = ∫ t in x..(1 / 2),
            Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) := by
          have hneg : -g x = ∫ t in x..(1 / 2),
              -Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) := by
            linarith [hftc, hghalf]
          calc
            g x = -(-g x) := (neg_neg _).symm
            _ = -∫ t in x..(1 / 2),
                  -Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) := by
                rw [hneg]
            _ = ∫ t in x..(1 / 2),
                  -(-Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t)) :=
                (intervalIntegral.integral_neg).symm
            _ = ∫ t in x..(1 / 2),
                  Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) := by
                refine intervalIntegral.integral_congr fun t _ ↦ by ring
        let C : ℝ := (2 * (N : ℝ) + 1) * Real.pi
        have hC_pos : 0 < C := by positivity [Real.pi_pos]
        let u : ℝ → ℝ := fun t ↦ (Real.sin (Real.pi * t))⁻¹
        let u' : ℝ → ℝ := fun t ↦ -(Real.pi * Real.cos (Real.pi * t)) / (Real.sin (Real.pi * t)) ^ 2
        let v : ℝ → ℝ := fun t ↦ -Real.cos (C * t) / C
        let v' : ℝ → ℝ := fun t ↦ Real.sin (C * t)
        have hsin_ne : ∀ t ∈ Set.uIcc x (1 / 2), Real.sin (Real.pi * t) ≠ 0 := by
          intro t ht
          rw [Set.uIcc_of_le hx_lt.le, Set.mem_Icc] at ht
          exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hx0.trans_le ht.1))
            (by nlinarith [Real.pi_pos, ht.2])).ne'
        have hu_deriv : ∀ t ∈ Set.uIcc x (1 / 2), HasDerivAt u (u' t) t := by
          intro t ht
          have hmul : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
            simpa using (hasDerivAt_id' t).const_mul Real.pi
          have hsin := (Real.hasDerivAt_sin (Real.pi * t)).comp t hmul
          exact (hsin.inv (hsin_ne t ht)).congr_deriv (by dsimp [u']; ring)
        have hv_deriv : ∀ t ∈ Set.uIcc x (1 / 2), HasDerivAt v (v' t) t := by
          intro t _
          have hmul : HasDerivAt (fun s : ℝ ↦ C * s) C t := by
            simpa using (hasDerivAt_id' t).const_mul C
          have hcos : HasDerivAt (fun s ↦ -Real.cos (C * s)) (-(-Real.sin (C * t) * C)) t :=
            ((Real.hasDerivAt_cos (C * t)).comp t hmul).neg
          convert hcos.div_const C using 1
          dsimp [v']
          field_simp [hC_pos.ne']
        have hu'_cont : ContinuousOn u' (Set.uIcc x (1 / 2)) := by
          refine ContinuousOn.div ?_ ?_ fun t ht ↦ pow_ne_zero 2 (hsin_ne t ht)
          · exact (continuous_const.mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id))).neg.continuousOn
          · exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).continuousOn
        have hv'_cont : ContinuousOn v' (Set.uIcc x (1 / 2)) :=
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
        have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
          hu'_cont.intervalIntegrable hv'_cont.intervalIntegrable
        have huv_eq :
            ∫ t in x..(1 / 2), u t * v' t =
              ∫ t in x..(1 / 2), Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          dsimp [u, v', C]
          ring
        rw [huv_eq] at hibp
        have hsinx_pos : 0 < Real.sin (Real.pi * x) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0) (by nlinarith [Real.pi_pos, hx_lt])
        have hbd1 : |u (1 / 2) * v (1 / 2)| ≤ 1 / C := by
          have hsin_half : Real.sin (Real.pi * (1 / 2)) = 1 := by
            rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
          dsimp [u, v]
          rw [hsin_half, inv_one, one_mul, abs_div, abs_neg, abs_of_pos hC_pos]
          exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hC_pos.le
        have hbd2 : |u x * v x| ≤ 1 / (C * Real.sin (Real.pi * x)) := by
          dsimp [u, v]
          rw [abs_mul, abs_inv, abs_of_pos hsinx_pos, abs_div, abs_neg, abs_of_pos hC_pos]
          calc
            (Real.sin (Real.pi * x))⁻¹ * (|Real.cos (C * x)| / C)
              ≤ (Real.sin (Real.pi * x))⁻¹ * (1 / C) := by
                  gcongr; exact Real.abs_cos_le_one _
            _ = 1 / (C * Real.sin (Real.pi * x)) := by ring
        have hint_bd : |∫ t in x..(1 / 2), u' t * v t| ≤
            (1 / C) * ((Real.sin (Real.pi * x))⁻¹ - 1) := by
          have hpt : ∀ t ∈ Set.Icc x (1 / 2),
              ‖u' t * v t‖ ≤ (1 / C) * (Real.pi * Real.cos (Real.pi * t) / (Real.sin (Real.pi * t)) ^ 2) := by
            intro t ht
            have hsin_t : 0 < Real.sin (Real.pi * t) :=
              Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hx0.trans_le ht.1))
                (by nlinarith [Real.pi_pos, ht.2])
            have hcos_t : 0 ≤ Real.cos (Real.pi * t) := by
              refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
              · nlinarith [Real.pi_pos, hx0.trans_le ht.1]
              · nlinarith [Real.pi_pos, ht.2]
            rw [Real.norm_eq_abs, abs_mul]
            dsimp [u', v]
            rw [abs_div, abs_neg, abs_of_nonneg (mul_nonneg Real.pi_pos.le hcos_t),
              abs_of_pos (pow_pos hsin_t 2), abs_div, abs_neg, abs_of_pos hC_pos]
            calc
              Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t) ^ 2 * (|Real.cos (C * t)| / C)
                ≤ Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t) ^ 2 * (1 / C) := by
                    gcongr; exact Real.abs_cos_le_one _
              _ = (1 / C) * (Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t) ^ 2) := by ring
          have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
            (μ := MeasureTheory.volume) (f := fun t ↦ u' t * v t) hx_lt.le
          rw [Real.norm_eq_abs] at hnorm_le
          have hv_cont : Continuous v :=
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)).neg.div_const C
          have hneg_u'_cont : ContinuousOn
              (fun t ↦ Real.pi * Real.cos (Real.pi * t) / (Real.sin (Real.pi * t)) ^ 2)
              (Set.uIcc x (1 / 2)) := by
            refine ContinuousOn.div ?_ ?_ fun t ht ↦ pow_ne_zero 2 (hsin_ne t ht)
            · exact (continuous_const.mul
                (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
            · exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).continuousOn
          have hrhs_cont : ContinuousOn
              (fun t ↦ (1 / C) * (Real.pi * Real.cos (Real.pi * t) / (Real.sin (Real.pi * t)) ^ 2))
              (Set.uIcc x (1 / 2)) :=
            hneg_u'_cont.const_mul (1 / C)
          have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx_lt.le
            (hu'_cont.mul hv_cont.continuousOn).norm.intervalIntegrable
            hrhs_cont.intervalIntegrable hpt
          have heval :
              ∫ t in x..(1 / 2), (1 / C) * (Real.pi * Real.cos (Real.pi * t) / (Real.sin (Real.pi * t)) ^ 2) =
                (1 / C) * ((Real.sin (Real.pi * x))⁻¹ - 1) := by
            rw [intervalIntegral.integral_const_mul]
            congr 1
            have hftc_u :
                ∫ t in x..(1 / 2), (Real.pi * Real.cos (Real.pi * t) / (Real.sin (Real.pi * t)) ^ 2) =
                  (-u (1 / 2)) - (-u x) := by
              refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -u t) ?_ hneg_u'_cont.intervalIntegrable
              intro t ht
              exact (hu_deriv t ht).neg.congr_deriv (by dsimp [u']; ring)
            rw [hftc_u]
            dsimp [u]
            rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, inv_one]
            ring
          calc
            |∫ t in x..(1 / 2), u' t * v t|
              ≤ ∫ t in x..(1 / 2), ‖u' t * v t‖ := hnorm_le
            _ ≤ ∫ t in x..(1 / 2), (1 / C) * (Real.pi * Real.cos (Real.pi * t) / (Real.sin (Real.pi * t)) ^ 2) :=
                hmono
            _ = (1 / C) * ((Real.sin (Real.pi * x))⁻¹ - 1) := heval
        have hg_le : |g x| ≤ 2 / (C * Real.sin (Real.pi * x)) := by
          rw [hgx_eq, hibp]
          calc
            |u (1 / 2) * v (1 / 2) - u x * v x - ∫ t in x..(1 / 2), u' t * v t|
              ≤ |u (1 / 2) * v (1 / 2) - u x * v x| + |∫ t in x..(1 / 2), u' t * v t| := abs_sub _ _
            _ ≤ (|u (1 / 2) * v (1 / 2)| + |u x * v x|) + |∫ t in x..(1 / 2), u' t * v t| := by
                gcongr; exact abs_sub _ _
            _ ≤ (1 / C + 1 / (C * Real.sin (Real.pi * x))) +
                  (1 / C) * ((Real.sin (Real.pi * x))⁻¹ - 1) := by gcongr
            _ = 2 / (C * Real.sin (Real.pi * x)) := by
                field_simp [hC_pos.ne', hsinx_pos.ne']
                ring
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        have hC_ge : 2 * (N : ℝ) ≤ C := by
          dsimp [C]
          nlinarith [Real.pi_gt_three]
        have hfinal : 2 / (C * Real.sin (Real.pi * x)) ≤ 1 / ((N : ℝ) * Real.sin (Real.pi * x)) := by
          rw [div_le_div_iff₀ (mul_pos hC_pos hsinx_pos) (mul_pos hN_pos hsinx_pos)]
          nlinarith [hsinx_pos]
        exact hg_le.trans hfinal
    intro N x hN hx0 hx1
    by_cases hx_half : x ≤ 1 / 2
    · exact hhalf_case N x hN hx0 hx_half
    · have h1x0 : 0 < 1 - x := by linarith
      have h1x_half : 1 - x ≤ 1 / 2 := by linarith
      have hsymm := hhalf_case N (1 - x) hN h1x0 h1x_half
      rw [truncSawtooth_one_sub, abs_neg,
        show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub] at hsymm
      exact hsymm

private lemma sepLogIntervalApprox_error_bound :
    ∀ (N P P' a b : ℕ), 1 ≤ N → 1 ≤ P → P < P' → P' ≤ 2 * P → 1 ≤ a → 1 ≤ b →
      (P : ℝ) / 4 ≤ (a : ℝ) * (b : ℝ) → (a : ℝ) * (b : ℝ) ≤ 4 * (P' : ℝ) →
      |(if P < a * b ∧ a * b ≤ P' then (1 : ℝ) else 0) - sepLogIntervalApprox N P P' a b| ≤
        1 / (2 * (N : ℝ) * |Real.log (((a : ℝ) * (b : ℝ)) / ((P : ℝ) + 1 / 2)) / 10|) +
        1 / (2 * (N : ℝ) * |Real.log (((a : ℝ) * (b : ℝ)) / ((P' : ℝ) + 1 / 2)) / 10|) := by
    intro N P P' a b hN hP hPP' hP'2P ha hb hlo hhi
    set ab : ℝ := (a : ℝ) * (b : ℝ)
    set u₁ : ℝ := Real.log (ab / ((P : ℝ) + 1 / 2)) / 10
    set u₂ : ℝ := Real.log (ab / ((P' : ℝ) + 1 / 2)) / 10
    have hP_pos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
    have hP'_pos : (0 : ℝ) < P' := by exact_mod_cast (by omega : 0 < P')
    have hP12_pos : (0 : ℝ) < (P : ℝ) + 1 / 2 := by linarith
    have hP'12_pos : (0 : ℝ) < (P' : ℝ) + 1 / 2 := by linarith
    have hab_pos : 0 < ab := by
      have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
      have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      exact mul_pos ha_pos hb_pos
    have hexp5 : (10 : ℝ) < Real.exp 5 := by
      have hexp1 : (2 : ℝ) < Real.exp 1 := by
        have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
        linarith
      calc
        (10 : ℝ) < 2 ^ 5 := by norm_num
        _ < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
        _ = Real.exp ((5 : ℕ) * 1) := (Real.exp_nat_mul 1 5).symm
        _ = Real.exp 5 := by norm_num
    have hlog10 : Real.log 10 < 5 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp5
    have hu1_bounds : |u₁| < 1 / 2 := by
      have hlo1 : (1 / 10 : ℝ) < ab / ((P : ℝ) + 1 / 2) := by
        have h1 : (P : ℝ) + 1 / 2 ≤ 3 / 2 * (P : ℝ) := by
          have : (1 : ℝ) ≤ P := by exact_mod_cast hP
          linarith
        rw [lt_div_iff₀ hP12_pos]
        nlinarith [hlo]
      have hhi1 : ab / ((P : ℝ) + 1 / 2) < 10 := by
        rw [div_lt_iff₀ hP12_pos]
        have h2P : (P' : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hP'2P
        nlinarith [hhi]
      have hlog_lo : -5 < Real.log (ab / ((P : ℝ) + 1 / 2)) := by
        have := Real.log_lt_log (by norm_num) hlo1
        rw [one_div, Real.log_inv] at this
        linarith
      have hlog_hi : Real.log (ab / ((P : ℝ) + 1 / 2)) < 5 :=
        (Real.log_lt_log (div_pos hab_pos hP12_pos) hhi1).trans hlog10
      rw [abs_lt]
      dsimp [u₁]
      constructor <;> linarith
    have hu2_bounds : |u₂| < 1 / 2 := by
      have hlo2 : (1 / 10 : ℝ) < ab / ((P' : ℝ) + 1 / 2) := by
        have h1 : (P' : ℝ) + 1 / 2 ≤ 2 * (P : ℝ) + 1 / 2 := by
          have : (P' : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hP'2P
          linarith
        have hab1 : (1 : ℝ) ≤ ab := by
          dsimp [ab]
          exact_mod_cast Nat.mul_pos ha hb
        rw [lt_div_iff₀ hP'12_pos]
        rcases eq_or_lt_of_le hP with rfl | hP2
        · linarith
        · have hP2_R : (2 : ℝ) ≤ P := by exact_mod_cast hP2
          linarith [hlo, h1, hP2_R]
      have hhi2 : ab / ((P' : ℝ) + 1 / 2) < 10 := by
        rw [div_lt_iff₀ hP'12_pos]
        nlinarith [hhi, hP'_pos]
      have hlog_lo : -5 < Real.log (ab / ((P' : ℝ) + 1 / 2)) := by
        have := Real.log_lt_log (by norm_num) hlo2
        rw [one_div, Real.log_inv] at this
        linarith
      have hlog_hi : Real.log (ab / ((P' : ℝ) + 1 / 2)) < 5 :=
        (Real.log_lt_log (div_pos hab_pos hP'12_pos) hhi2).trans hlog10
      rw [abs_lt]
      dsimp [u₂]
      constructor <;> linarith
    have hu1_pos_iff : 0 < u₁ ↔ P < a * b := by
      dsimp [u₁]
      rw [div_pos_iff_of_pos_right (by norm_num), Real.log_pos_iff (div_pos hab_pos hP12_pos).le,
        one_lt_div hP12_pos]
      constructor
      · intro h
        by_contra hle
        have hle' : (a * b : ℕ) ≤ P := Nat.le_of_not_lt hle
        have hle_R : ab ≤ (P : ℝ) := by dsimp [ab]; exact_mod_cast hle'
        linarith
      · intro h
        have h1 : (P + 1 : ℕ) ≤ a * b := h
        have h1_R : (P : ℝ) + 1 ≤ ab := by dsimp [ab]; exact_mod_cast h1
        linarith
    have hu1_ne : u₁ ≠ 0 := by
      intro h0
      dsimp [u₁] at h0
      have hlog0 : Real.log (ab / ((P : ℝ) + 1 / 2)) = 0 := by linarith
      rw [Real.log_eq_zero] at hlog0
      rcases hlog0 with h | h | h
      · have := div_pos hab_pos hP12_pos; linarith
      · have h1 : ab = (P : ℝ) + 1 / 2 := (div_eq_one_iff_eq hP12_pos.ne').mp h
        have h2 : ((2 * (a * b) : ℕ) : ℝ) = ((2 * P + 1 : ℕ) : ℝ) := by
          push_cast; dsimp [ab] at h1; linarith
        have h3 : 2 * (a * b) = 2 * P + 1 := Nat.cast_injective h2
        omega
      · have := div_pos hab_pos hP12_pos; linarith
    have hu2_pos_iff : 0 < u₂ ↔ P' < a * b := by
      dsimp [u₂]
      rw [div_pos_iff_of_pos_right (by norm_num), Real.log_pos_iff (div_pos hab_pos hP'12_pos).le,
        one_lt_div hP'12_pos]
      constructor
      · intro h
        by_contra hle
        have hle' : (a * b : ℕ) ≤ P' := Nat.le_of_not_lt hle
        have hle_R : ab ≤ (P' : ℝ) := by dsimp [ab]; exact_mod_cast hle'
        linarith
      · intro h
        have h1 : (P' + 1 : ℕ) ≤ a * b := h
        have h1_R : (P' : ℝ) + 1 ≤ ab := by dsimp [ab]; exact_mod_cast h1
        linarith
    have hu2_ne : u₂ ≠ 0 := by
      intro h0
      dsimp [u₂] at h0
      have hlog0 : Real.log (ab / ((P' : ℝ) + 1 / 2)) = 0 := by linarith
      rw [Real.log_eq_zero] at hlog0
      rcases hlog0 with h | h | h
      · have := div_pos hab_pos hP'12_pos; linarith
      · have h1 : ab = (P' : ℝ) + 1 / 2 := (div_eq_one_iff_eq hP'12_pos.ne').mp h
        have h2 : ((2 * (a * b) : ℕ) : ℝ) = ((2 * P' + 1 : ℕ) : ℝ) := by
          push_cast; dsimp [ab] at h1; linarith
        have h3 : 2 * (a * b) = 2 * P' + 1 := Nat.cast_injective h2
        omega
      · have := div_pos hab_pos hP'12_pos; linarith
    have herr_u : ∀ u : ℝ, u ≠ 0 → |u| < 1 / 2 →
        |(if 0 < u then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) - u - truncSawtooth N u| ≤
          1 / (2 * (N : ℝ) * |u|) := by
      intro u hu_ne hu_bd
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
      · have hmu : 0 < -u := by linarith
        rw [ite_eq_right (not_lt.mpr hu_neg.le), abs_of_neg hu_neg]
        have h1 := truncSawtooth_error_bound N (-u) hN (by linarith) (by linarith [abs_of_neg hu_neg])
        have hjord := two_mul_le_sin_pi_mul (t := -u) (by linarith)
          (by linarith [abs_of_neg hu_neg])
        have hsin_le : 1 / ((N : ℝ) * Real.sin (Real.pi * (-u))) ≤ 1 / (2 * (N : ℝ) * (-u)) := by
          have hpos1 : 0 < 2 * (N : ℝ) * (-u) := by positivity
          have hmul : 2 * (N : ℝ) * (-u) ≤ (N : ℝ) * Real.sin (Real.pi * (-u)) := by
            linarith [mul_le_mul_of_nonneg_left hjord hN_pos.le]
          exact one_div_le_one_div_of_le hpos1 hmul
        rw [truncSawtooth_neg] at h1
        have heq : -(1 / 2 : ℝ) - u - truncSawtooth N u = -((1 / 2 - -u) - -truncSawtooth N u) := by
          ring
        rw [heq, abs_neg]
        exact h1.trans hsin_le
      · rw [ite_eq_left hu_pos, abs_of_pos hu_pos]
        have h1 := truncSawtooth_error_bound N u hN hu_pos (by linarith [abs_of_pos hu_pos])
        have hjord := two_mul_le_sin_pi_mul (t := u) hu_pos.le (by linarith [abs_of_pos hu_pos])
        have hsin_le : 1 / ((N : ℝ) * Real.sin (Real.pi * u)) ≤ 1 / (2 * (N : ℝ) * u) := by
          have hpos1 : 0 < 2 * (N : ℝ) * u := by positivity
          have hmul : 2 * (N : ℝ) * u ≤ (N : ℝ) * Real.sin (Real.pi * u) := by
            linarith [mul_le_mul_of_nonneg_left hjord hN_pos.le]
          exact one_div_le_one_div_of_le hpos1 hmul
        exact h1.trans hsin_le
    have hsep_eq :
        sepLogIntervalApprox N P P' a b =
          (u₁ - u₂) + truncSawtooth N u₁ - truncSawtooth N u₂ := by
      rw [sepLogIntervalApprox]
      have hlog_sub :
          Real.log (((P' : ℝ) + 1 / 2) / ((P : ℝ) + 1 / 2)) / 10 = u₁ - u₂ := by
        dsimp [u₁, u₂]
        rw [Real.log_div hP'12_pos.ne' hP12_pos.ne',
          Real.log_div hab_pos.ne' hP12_pos.ne',
          Real.log_div hab_pos.ne' hP'12_pos.ne']
        ring
      rw [hlog_sub]
    have he1 := herr_u u₁ hu1_ne hu1_bounds
    have he2 := herr_u u₂ hu2_ne hu2_bounds
    rw [hsep_eq]
    by_cases h1 : P < a * b
    · have hu1_pos : 0 < u₁ := hu1_pos_iff.mpr h1
      by_cases h2 : a * b ≤ P'
      · have hu2_neg : ¬ 0 < u₂ := fun hc ↦ absurd (hu2_pos_iff.mp hc) (not_lt.mpr h2)
        rw [ite_eq_left ⟨h1, h2⟩]
        rw [ite_eq_left hu1_pos] at he1
        rw [ite_eq_right hu2_neg] at he2
        have hdiff :
            (1 : ℝ) - ((u₁ - u₂) + truncSawtooth N u₁ - truncSawtooth N u₂) =
              ((1 / 2 - u₁ - truncSawtooth N u₁) - (-(1 / 2) - u₂ - truncSawtooth N u₂)) := by
          ring
        rw [hdiff]
        exact (abs_sub _ _).trans (add_le_add he1 he2)
      · have hu2_pos : 0 < u₂ := hu2_pos_iff.mpr (lt_of_not_ge h2)
        rw [ite_eq_right (fun h ↦ h2 h.2)]
        rw [ite_eq_left hu1_pos] at he1
        rw [ite_eq_left hu2_pos] at he2
        have hdiff :
            (0 : ℝ) - ((u₁ - u₂) + truncSawtooth N u₁ - truncSawtooth N u₂) =
              ((1 / 2 - u₁ - truncSawtooth N u₁) - (1 / 2 - u₂ - truncSawtooth N u₂)) := by
          ring
        rw [hdiff]
        exact (abs_sub _ _).trans (add_le_add he1 he2)
    · have hu1_neg : ¬ 0 < u₁ := fun hc ↦ h1 (hu1_pos_iff.mp hc)
      have h2_le : a * b ≤ P' := (Nat.le_of_not_lt h1).trans hPP'.le
      have hu2_neg : ¬ 0 < u₂ := fun hc ↦ absurd (hu2_pos_iff.mp hc) (not_lt.mpr h2_le)
      rw [ite_eq_right (fun h ↦ h1 h.1)]
      rw [ite_eq_right hu1_neg] at he1
      rw [ite_eq_right hu2_neg] at he2
      have hdiff :
          (0 : ℝ) - ((u₁ - u₂) + truncSawtooth N u₁ - truncSawtooth N u₂) =
            ((-(1 / 2) - u₁ - truncSawtooth N u₁) - (-(1 / 2) - u₂ - truncSawtooth N u₂)) := by
        ring
      rw [hdiff]
      exact (abs_sub _ _).trans (add_le_add he1 he2)

/-- **A2_04b1.2 (Elementary Truncated Sawtooth Error & Separable Log-Interval Indicator)**:
1. For `x ∈ (0, 1)` and `N ≥ 1`, `|(1/2 - x) - truncSawtooth N x| ≤ 1 / (N * Real.sin (Real.pi * x))`.
2. For `1 ≤ P < P' ≤ 2 * P`, `a, b ≥ 1` with `(P : ℝ) / 4 ≤ a * b ≤ 4 * P'`,
   `|(if P < a * b ∧ a * b ≤ P' then (1 : ℝ) else 0) - sepLogIntervalApprox N P P' a b| ≤
     1 / (2 * N * |Real.log ((a * b : ℝ) / (P + 1/2)) / 10|) +
     1 / (2 * N * |Real.log ((a * b : ℝ) / (P' + 1/2)) / 10|)`.
3. Exact real-valued factorization of `truncSawtooth N (Real.log ((a * b : ℝ) / Q) / 10)` into
   `sin`/`cos` of `log a` times `cos`/`sin` of `log b`. -/
theorem truncSawtooth_and_sepLogIntervalApprox_bounds :
    (∀ (N : ℕ) (x : ℝ), 1 ≤ N → 0 < x → x < 1 →
      |(1 / 2 - x) - truncSawtooth N x| ≤ 1 / ((N : ℝ) * Real.sin (Real.pi * x))) ∧
    (∀ (N P P' a b : ℕ), 1 ≤ N → 1 ≤ P → P < P' → P' ≤ 2 * P → 1 ≤ a → 1 ≤ b →
      (P : ℝ) / 4 ≤ (a : ℝ) * (b : ℝ) → (a : ℝ) * (b : ℝ) ≤ 4 * (P' : ℝ) →
      |(if P < a * b ∧ a * b ≤ P' then (1 : ℝ) else 0) - sepLogIntervalApprox N P P' a b| ≤
        1 / (2 * (N : ℝ) * |Real.log (((a : ℝ) * (b : ℝ)) / ((P : ℝ) + 1 / 2)) / 10|) +
        1 / (2 * (N : ℝ) * |Real.log (((a : ℝ) * (b : ℝ)) / ((P' : ℝ) + 1 / 2)) / 10|)) ∧
    (∀ (N a b : ℕ) (Q : ℝ), 1 ≤ a → 1 ≤ b → 0 < Q →
      truncSawtooth N (Real.log (((a : ℝ) * (b : ℝ)) / Q) / 10) =
        (1 / Real.pi) * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
          (Real.sin ((Real.pi * (k : ℝ) / 5) * Real.log (a : ℝ)) *
              Real.cos ((Real.pi * (k : ℝ) / 5) * (Real.log (b : ℝ) - Real.log Q)) +
           Real.cos ((Real.pi * (k : ℝ) / 5) * Real.log (a : ℝ)) *
              Real.sin ((Real.pi * (k : ℝ) / 5) * (Real.log (b : ℝ) - Real.log Q)))) := by
  refine ⟨truncSawtooth_error_bound, sepLogIntervalApprox_error_bound, ?_⟩
  · intro N a b Q ha hb hQ
    rw [truncSawtooth]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have harg :
        2 * Real.pi * (k : ℝ) * (Real.log (((a : ℝ) * (b : ℝ)) / Q) / 10) =
          (Real.pi * (k : ℝ) / 5) * Real.log (a : ℝ) +
            (Real.pi * (k : ℝ) / 5) * (Real.log (b : ℝ) - Real.log Q) := by
      rw [Real.log_div (mul_pos ha_pos hb_pos).ne' hQ.ne', Real.log_mul ha_pos.ne' hb_pos.ne']
      ring
    rw [harg, Real.sin_add]
    ring

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    calc
      ∑ x ∈ t i ∪ s.biUnion t, f x
        ≤ ∑ x ∈ t i, f x + ∑ x ∈ s.biUnion t, f x := by
            have hui := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
            have hinter_nn : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x :=
              Finset.sum_nonneg fun x _ ↦ hf x
            linarith
      _ ≤ ∑ x ∈ t i, f x + ∑ j ∈ s, ∑ x ∈ t j, f x := add_le_add le_rfl ih

/-- **A2_04b1.3 (`T116.5` Dyadic `h`-Wrapper with Unconditional `Q = min(2 H₀ R, Q_star)`)**:
For any dyadic `M`-block (`5 ≤ M₁ ≤ M₂ ≤ 2 * M₁`), dyadic `R`-block (`1 ≤ R`), `1 ≤ J`,
`1 ≤ Q_star`, `0 < X`, `0 ≤ B_max`, and real weights `α, β` (`|β r| ≤ B_max`), bounds
`∑ h ∈ Finset.Icc 1 (2 * J), (1 / h) * ‖∑_{m, r : K₁ < m*r ≤ K₂} α m * β r * e(X * h / (m * r))‖`
by summing `T116.5` over `⌈log₂(2J)⌉ + 1` dyadic blocks `H₀ = 2^j` with `Q = min (2 * H₀ * R) Q_star`. -/
theorem sum_inv_h_norm_dispersed_typeII_le
    {M₁ M₂ R K₁ K₂ J Q_star : ℕ} {X B_max : ℝ} (α β : ℕ → ℝ)
    (hM₁ : 5 ≤ M₁) (hM : M₁ ≤ M₂) (hM₂ : M₂ ≤ 2 * M₁)
    (hR : 1 ≤ R) (hJ : 1 ≤ J) (hQs : 1 ≤ Q_star)
    (hX : 0 < X) (hB_nn : 0 ≤ B_max)
    (hβ : ∀ r ∈ Finset.Ico R (2 * R), |β r| ≤ B_max) :
    ∑ h ∈ Finset.Icc 1 (2 * J),
        (1 / (h : ℝ)) *
          ‖∑ m ∈ Finset.Ico M₁ M₂,
              ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
                ((α m * β r : ℝ) : ℂ) *
                  Andrica.Vendor.e (X * (h : ℝ) / ((m * r : ℕ) : ℝ))‖ ≤
      ((Nat.log 2 (2 * J) + 1 : ℕ) : ℝ) *
        Real.sqrt (∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) * B_max *
          Real.sqrt (4 * (R : ℝ) *
            (8 * ((M₂ - M₁ : ℕ) : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) *
                (1 / (Q_star : ℝ) + 1 / (2 * (R : ℝ))) +
              128 * (R : ℝ) *
                (32 * (((M₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) / X) +
                  64 * (X * (Q_star : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
                  800 * Real.sqrt (X * (Q_star : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2))))) := by
  have _ := hJ
  let S : ℕ → ℂ := fun h ↦
    ∑ m ∈ Finset.Ico M₁ M₂,
      ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
        ((α m * β r : ℝ) : ℂ) * Andrica.Vendor.e (X * (h : ℝ) / ((m * r : ℕ) : ℝ))
  let A_sq : ℝ := ∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2
  let Inside : ℝ := 4 * (R : ℝ) *
    (8 * ((M₂ - M₁ : ℕ) : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) *
        (1 / (Q_star : ℝ) + 1 / (2 * (R : ℝ))) +
      128 * (R : ℝ) *
        (32 * (((M₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) / X) +
          64 * (X * (Q_star : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
          800 * Real.sqrt (X * (Q_star : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2))))
  have hInside_nn : 0 ≤ Inside := by
    have hlog2R : 0 ≤ Real.log (2 * (R : ℝ)) := by
      refine Real.log_nonneg ?_
      have : (1 : ℝ) ≤ R := by exact_mod_cast hR
      linarith
    have hM1_pos : (0 : ℝ) < M₁ := by exact_mod_cast (by omega : 0 < M₁)
    have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    dsimp [Inside]
    positivity
  have hblock : ∀ H₀ : ℕ, 1 ≤ H₀ →
      ∑ h ∈ Finset.Ico H₀ (2 * H₀), (1 / (h : ℝ)) * ‖S h‖ ≤
        Real.sqrt A_sq * B_max * Real.sqrt Inside := by
    intro H₀ hH₀
    let Q : ℕ := min (2 * H₀ * R) Q_star
    have hQ₁ : 1 ≤ Q := le_min (Nat.mul_pos (Nat.mul_pos (by omega) hH₀) hR) hQs
    have hQ_hi : Q ≤ 2 * H₀ * R := min_le_left _ _
    have hQ_le_Qs : (Q : ℝ) ≤ (Q_star : ℝ) := by exact_mod_cast min_le_right (2 * H₀ * R) Q_star
    have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
    have hH₀_pos : (0 : ℝ) < H₀ := by exact_mod_cast (by omega : 0 < H₀)
    have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    have hM1_pos : (0 : ℝ) < M₁ := by exact_mod_cast (by omega : 0 < M₁)
    have hQs_pos : (0 : ℝ) < Q_star := by exact_mod_cast (by omega : 0 < Q_star)
    let η : ℕ → ℂ := fun h ↦
      (((H₀ : ℝ) / (h : ℝ) : ℝ) : ℂ) *
        (if S h = 0 then 0 else starRingEnd ℂ (S h) / ((‖S h‖ : ℝ) : ℂ))
    have hη : ∀ h ∈ Finset.Ico H₀ (2 * H₀), ‖η h‖ ≤ 1 := by
      intro h hh
      have hh_mem := Finset.mem_Ico.mp hh
      have hh_pos : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
      have hH₀_le_h : (H₀ : ℝ) ≤ h := by exact_mod_cast hh_mem.1
      have hratio_nn : 0 ≤ (H₀ : ℝ) / (h : ℝ) := div_nonneg hH₀_pos.le hh_pos.le
      have hratio_le1 : (H₀ : ℝ) / (h : ℝ) ≤ 1 := (div_le_one hh_pos).mpr hH₀_le_h
      dsimp [η]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hratio_nn]
      by_cases hS0 : S h = 0
      · rw [ite_eq_left hS0, norm_zero, mul_zero]; norm_num
      · rw [ite_eq_right hS0, norm_div, Complex.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hS0), mul_one]
        exact hratio_le1
    have hη_mul_S : ∀ h ∈ Finset.Ico H₀ (2 * H₀),
        η h * S h = ((((H₀ : ℝ) / (h : ℝ)) * ‖S h‖ : ℝ) : ℂ) := by
      intro h _
      dsimp [η]
      by_cases hS0 : S h = 0
      · rw [ite_eq_left hS0, hS0, norm_zero, mul_zero, mul_zero, Complex.ofReal_zero]
      · rw [ite_eq_right hS0]
        have hnorm_ne : (‖S h‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hS0)
        have hconj : starRingEnd ℂ (S h) * S h = ((‖S h‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj']
          norm_cast
        calc
          (((H₀ : ℝ) / (h : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ (S h) / ((‖S h‖ : ℝ) : ℂ)) * S h
            = (((H₀ : ℝ) / (h : ℝ) : ℝ) : ℂ) * ((starRingEnd ℂ (S h) * S h) / ((‖S h‖ : ℝ) : ℂ)) := by
                ring
          _ = (((H₀ : ℝ) / (h : ℝ) : ℝ) : ℂ) * ((((‖S h‖ ^ 2 : ℝ) : ℂ) / ((‖S h‖ : ℝ) : ℂ))) := by
                rw [hconj]
          _ = (((H₀ : ℝ) / (h : ℝ) : ℝ) : ℂ) * ((‖S h‖ : ℝ) : ℂ) := by
                congr 1
                rw [Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hnorm_ne]
          _ = ((((H₀ : ℝ) / (h : ℝ)) * ‖S h‖ : ℝ) : ℂ) := by
                rw [← Complex.ofReal_mul]
    have hsum_lhs_eq :
        ‖∑ m ∈ Finset.Ico M₁ M₂,
            (α m : ℂ) *
              ∑ h ∈ Finset.Ico H₀ (2 * H₀),
                ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
                  η h * (β r : ℂ) *
                    Andrica.Vendor.e (X * (h : ℝ) / ((m * r : ℕ) : ℝ))‖ =
          (H₀ : ℝ) * ∑ h ∈ Finset.Ico H₀ (2 * H₀), (1 / (h : ℝ)) * ‖S h‖ := by
      have hrearr :
          (∑ m ∈ Finset.Ico M₁ M₂,
              (α m : ℂ) *
                ∑ h ∈ Finset.Ico H₀ (2 * H₀),
                  ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
                    η h * (β r : ℂ) *
                      Andrica.Vendor.e (X * (h : ℝ) / ((m * r : ℕ) : ℝ))) =
            ∑ h ∈ Finset.Ico H₀ (2 * H₀), η h * S h := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        dsimp [S]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        push_cast
        ring
      rw [hrearr, Finset.sum_congr rfl hη_mul_S, ← Complex.ofReal_sum, Complex.norm_real]
      have hsum_nn : 0 ≤ ∑ h ∈ Finset.Ico H₀ (2 * H₀), (H₀ : ℝ) / (h : ℝ) * ‖S h‖ :=
        Finset.sum_nonneg fun h _ ↦ mul_nonneg (div_nonneg hH₀_pos.le (Nat.cast_nonneg h)) (norm_nonneg _)
      rw [Real.norm_of_nonneg hsum_nn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ by ring
    have ht116 := norm_sum_dispersed_typeII_hyperbolic_all_pos_sq_le
      (H₀ := H₀) (M₁ := M₁) (M₂ := M₂) (R := R) (K₁ := K₁) (K₂ := K₂) (Q := Q)
      (X := X) (B_max := B_max) α η β hH₀ hM₁ hM hM₂ hR hQ₁ hQ_hi hX hB_nn hη hβ
    rw [hsum_lhs_eq] at ht116
    have hinvQ_le : 1 / (Q : ℝ) ≤ 1 / (Q_star : ℝ) + 1 / (2 * (R : ℝ)) := by
      dsimp only [Q]
      rcases min_cases (2 * H₀ * R) Q_star with ⟨hQ_eq, _⟩ | ⟨hQ_eq, _⟩
      · have h2R_le_Q : 2 * (R : ℝ) ≤ ((min (2 * H₀ * R) Q_star : ℕ) : ℝ) := by
          rw [hQ_eq]
          have : 2 * R ≤ 2 * H₀ * R := by nlinarith
          exact_mod_cast this
        have h1 : 1 / ((min (2 * H₀ * R) Q_star : ℕ) : ℝ) ≤ 1 / (2 * (R : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) h2R_le_Q
        have h2 : (0 : ℝ) ≤ 1 / (Q_star : ℝ) := by positivity
        linarith
      · rw [hQ_eq]
        have h2 : (0 : ℝ) ≤ 1 / (2 * (R : ℝ)) := by positivity
        linarith
    have hlog2R_nn : 0 ≤ Real.log (2 * (R : ℝ)) := by
      refine Real.log_nonneg ?_
      have : (1 : ℝ) ≤ R := by exact_mod_cast hR
      linarith
    have hsqrt_le :
        Real.sqrt (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)) ≤
          Real.sqrt (X * (Q_star : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)) := by
      refine Real.sqrt_le_sqrt ?_
      gcongr
    have hrhs_le :
        (4 * (H₀ : ℝ) * (R : ℝ) / (Q : ℝ)) * A_sq * B_max ^ 2 *
          (8 * ((M₂ - M₁ : ℕ) : ℝ) * (H₀ : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) +
            128 * (H₀ : ℝ) * (R : ℝ) * (Q : ℝ) *
              (32 * (((M₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) / X) +
                64 * (X * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
                800 * Real.sqrt (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)))) ≤
          (H₀ : ℝ) ^ 2 * (A_sq * B_max ^ 2 * Inside) := by
      have h1 :
          (4 * (H₀ : ℝ) * (R : ℝ) / (Q : ℝ)) * A_sq * B_max ^ 2 *
            (8 * ((M₂ - M₁ : ℕ) : ℝ) * (H₀ : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) +
              128 * (H₀ : ℝ) * (R : ℝ) * (Q : ℝ) *
                (32 * (((M₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) / X) +
                  64 * (X * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
                  800 * Real.sqrt (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)))) =
            (H₀ : ℝ) ^ 2 * (A_sq * B_max ^ 2 * (4 * (R : ℝ) *
              (8 * ((M₂ - M₁ : ℕ) : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) * (1 / (Q : ℝ)) +
                128 * (R : ℝ) *
                  (32 * (((M₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) / X) +
                    64 * (X * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
                    800 * Real.sqrt (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)))))) := by
        field_simp [hQ_pos.ne']
      rw [h1]
      have hA_nn : 0 ≤ A_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hterm1 :
          8 * ((M₂ - M₁ : ℕ) : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) * (1 / (Q : ℝ)) ≤
            8 * ((M₂ - M₁ : ℕ) : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) *
              (1 / (Q_star : ℝ) + 1 / (2 * (R : ℝ))) :=
        mul_le_mul_of_nonneg_left hinvQ_le (by positivity)
      have hterm2 :
          128 * (R : ℝ) *
              (32 * (((M₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) / X) +
                64 * (X * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
                800 * Real.sqrt (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2))) ≤
            128 * (R : ℝ) *
              (32 * (((M₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) / X) +
                64 * (X * (Q_star : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
                800 * Real.sqrt (X * (Q_star : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine add_le_add (add_le_add le_rfl ?_) ?_
        · gcongr
        · exact mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
      have hInside_le :
          4 * (R : ℝ) *
              (8 * ((M₂ - M₁ : ℕ) : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) * (1 / (Q : ℝ)) +
                128 * (R : ℝ) *
                  (32 * (((M₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) / X) +
                    64 * (X * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
                    800 * Real.sqrt (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)))) ≤ Inside :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hInside_le (mul_nonneg hA_nn (sq_nonneg B_max)))
        (sq_nonneg (H₀ : ℝ))
    have hsq_le :
        ((H₀ : ℝ) * ∑ h ∈ Finset.Ico H₀ (2 * H₀), (1 / (h : ℝ)) * ‖S h‖) ^ 2 ≤
          ((H₀ : ℝ) * (Real.sqrt A_sq * B_max * Real.sqrt Inside)) ^ 2 := by
      have hrhs_eq :
          (H₀ : ℝ) ^ 2 * (A_sq * B_max ^ 2 * Inside) =
            ((H₀ : ℝ) * (Real.sqrt A_sq * B_max * Real.sqrt Inside)) ^ 2 := by
        have hA_nn : 0 ≤ A_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt hInside_nn]
      exact (ht116.trans hrhs_le).trans_eq hrhs_eq
    have hsum_nn : 0 ≤ ∑ h ∈ Finset.Ico H₀ (2 * H₀), (1 / (h : ℝ)) * ‖S h‖ :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (norm_nonneg _)
    have hsqrt_both := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (mul_nonneg hH₀_pos.le hsum_nn),
      Real.sqrt_sq (mul_nonneg hH₀_pos.le (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB_nn)
        (Real.sqrt_nonneg _)))] at hsqrt_both
    exact le_of_mul_le_mul_left hsqrt_both hH₀_pos
  have hcover :
      Finset.Icc 1 (2 * J) ⊆
        (Finset.range (Nat.log 2 (2 * J) + 1)).biUnion
          (fun j ↦ Finset.Ico (2 ^ j) (2 * 2 ^ j)) := by
    intro h hh
    have hh_icc := Finset.mem_Icc.mp hh
    have h1 : h ≠ 0 := by omega
    have hlog_le : Nat.log 2 h ≤ Nat.log 2 (2 * J) := Nat.log_mono_right hh_icc.2
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 h, Finset.mem_range.mpr (Nat.lt_succ_of_le hlog_le), ?_⟩
    refine Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 h1, ?_⟩
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) h
    omega
  calc
    ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) * ‖S h‖
      ≤ ∑ h ∈ (Finset.range (Nat.log 2 (2 * J) + 1)).biUnion
            (fun j ↦ Finset.Ico (2 ^ j : ℕ) (2 * 2 ^ j)),
          (1 / (h : ℝ)) * ‖S h‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦
          mul_nonneg (by positivity) (norm_nonneg _)
    _ ≤ ∑ j ∈ Finset.range (Nat.log 2 (2 * J) + 1),
          ∑ h ∈ Finset.Ico (2 ^ j : ℕ) (2 * 2 ^ j), (1 / (h : ℝ)) * ‖S h‖ :=
        sum_biUnion_le_of_nonneg _ _ fun _ ↦ mul_nonneg (by positivity) (norm_nonneg _)
    _ ≤ ∑ _ ∈ Finset.range (Nat.log 2 (2 * J) + 1),
          Real.sqrt A_sq * B_max * Real.sqrt Inside :=
        Finset.sum_le_sum fun j _ ↦ hblock (2 ^ j) (Nat.one_le_pow j 2 (by decide))
    _ = ((Nat.log 2 (2 * J) + 1 : ℕ) : ℝ) * Real.sqrt A_sq * B_max * Real.sqrt Inside := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

end Andrica
