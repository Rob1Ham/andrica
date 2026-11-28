import Andrica.Counterexample
import Andrica.RosserIwaniecMainTerms
import Andrica.RichertWeightedSieveIdentity

/-!
# Task `A2_03` — Unconditional `P₃` Almost-Prime in Every Sufficiently Large Andrica Window (Richert Sieve)

Isolated Neon proof task (`Andrica/Tasks/A2_03_UnconditionalP3RichertSieve.lean`).
Second unconditional worst-window milestone of Track A2 (zero exceptional set, zero RH/GRH!):
upgrades `P₄` (`A2_02`) to **`P₃`** (`m.primeFactorsList.length ≤ 3`) in every sufficiently large
Andrica window `counterexampleInterval n` using Richert's logarithmic weighted sieve (`A2_03a`)
combined with the Rosser–Iwaniec linear sieve (`A2_01d` + `A2_01e2`) at trivial level `D = X^{499/1000}`.

### Gate 0 Verified Parameters (`research/scratch/wave44_gate0_a2_p4_p3_p2.py`)
- `r = 3`, `α = 499 / 1000`, `v = 199 / 50` (`3.98`), `u = 67 / 50` (`1.34`), `Λ = 6523 / 5000` (`1.3046`).
- `D := (X : ℝ) ^ (499 / 1000 : ℝ)`, `z := ⌊D ^ (50 / 199 : ℝ)⌋₊`, `y := D ^ (50 / 67 : ℝ)`.
- `Λ + u / α = 9954977 / 2495000 < 3.99 < 4`, so `Real.log (m : ℝ) < (4 - Λ) * Real.log y`
  for every `m ∈ Finset.Ioc X (X + ⌊2√X⌋₊ + 1)` once `X` is sufficiently large.
- Inclusive upper prime cutoff `p ∈ (⌊y⌋₊ + 1).primesBelow \ z.primesBelow` (`A2_Gate0` fix!).
- Every `p ∈ [z, ⌊y⌋₊]` has `s_p = Real.log (D / p) / Real.log z ∈ [1.005, 2.99] ⊂ (1, 3]`,
  where `riPhiUpper s_p = riM / s_p`, and `(z : ℝ) ≤ D / p` holds (`0.125377 < 0.126612`).
- Remainder sum: `D + (1/Λ) ∑_{z ≤ p ≤ ⌊y⌋₊} (D / p) ≤ 3 * D = 3 * X^{499/1000} = o(H / log X)`.
- `p²`-bad count (`A2_03a.3`): `≤ 2 * H / z + ⌊y⌋₊ = O(X^{0.375}) = o(H / log X)`.
- Main term: partitioning `t = log p / log D ∈ [1/v, 1/u]` into `K` equal subintervals (using
  `A2_01a.2` Mertens 2nd on each subinterval and monotonicity of `(1 - u t) / (1 - t)`),
  the Riemann sum converges to `∫_{1/v}^{1/u} ((1 - u t) / t) * (1 / (1 - t)) dt`, leaving
  `≥ H * mertensProd z * (riM / v) * (1 / 2 - o(1)) ≫ H / log X` by `A2_03a.4` (`P₃` bracket `≥ 1/2`!)
  and `A2_01e1.1` (`riDeltaL / riM ≤ 13 / 1000`)!
- Applying `exists_mem_primeFactorsList_length_le_of_richert_sum` (`A2_03a.2`) yields `P₃`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Finset Filter MeasureTheory

/-! ### Section 1: Discrete `Ioc` Divisibility & Rosser–Iwaniec Sifted Bounds -/

private lemma card_Ioc_filter_dvd_eq (X H d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Ioc X (X + H)).filter (d ∣ ·)).card = (X + H) / d - X / d := by
  have hd_pos : 0 < d := by omega
  have h_bij :
      ((Finset.Ioc X (X + H)).filter (d ∣ ·)).card =
        (Finset.Ioc (X / d) ((X + H) / d)).card := by
    refine Finset.card_bij (fun m _ ↦ m / d) ?_ ?_ ?_
    · intro m hm
      have hm_f := Finset.mem_filter.mp hm
      have hm_ioc := Finset.mem_Ioc.mp hm_f.1
      have hm_eq : d * (m / d) = m := Nat.mul_div_cancel' hm_f.2
      have hlt : X / d < m / d := by
        by_contra hle
        have hle' : m / d ≤ X / d := Nat.le_of_not_lt hle
        have hmul : m ≤ d * (X / d) := by
          rw [← hm_eq]; exact Nat.mul_le_mul_left d hle'
        have := hmul.trans (Nat.mul_div_le X d)
        omega
      exact Finset.mem_Ioc.mpr ⟨hlt, Nat.div_le_div_right hm_ioc.2⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 : d * (m₁ / d) = m₁ := Nat.mul_div_cancel' (Finset.mem_filter.mp hm₁).2
      have h2 : d * (m₂ / d) = m₂ := Nat.mul_div_cancel' (Finset.mem_filter.mp hm₂).2
      rw [← h1, ← h2, heq]
    · intro k hk
      have hk_ioc := Finset.mem_Ioc.mp hk
      refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right d k⟩, ?_⟩
      · have hX_lt : X < d * (X / d + 1) := Nat.lt_mul_div_succ X hd_pos
        have hle : d * (X / d + 1) ≤ d * k := Nat.mul_le_mul_left d hk_ioc.1
        omega
      · exact (Nat.mul_le_mul_left d hk_ioc.2).trans (Nat.mul_div_le (X + H) d)
      · exact Nat.mul_div_right k hd_pos
  rw [h_bij, Nat.card_Ioc]

private lemma abs_card_Ioc_filter_dvd_sub_le (X H d : ℕ) (hd : 1 ≤ d) :
    |(((Finset.Ioc X (X + H)).filter (d ∣ ·)).card : ℝ) - (H : ℝ) / (d : ℝ)| ≤ 1 := by
  rw [card_Ioc_filter_dvd_eq X H d hd]
  have hd_pos : 0 < d := by omega
  have h_le_sub : X / d ≤ (X + H) / d := Nat.div_le_div_right (Nat.le_add_right X H)
  have hX1 : d * (X / d) ≤ X := Nat.mul_div_le X d
  have hX2 : X < d * (X / d) + d := by
    have := Nat.lt_mul_div_succ X hd_pos; linarith only [this]
  have hXH1 : d * ((X + H) / d) ≤ X + H := Nat.mul_div_le (X + H) d
  have hXH2 : X + H < d * ((X + H) / d) + d := by
    have := Nat.lt_mul_div_succ (X + H) hd_pos; linarith only [this]
  have h_nat_lo : H ≤ d * ((X + H) / d - X / d) + d := by
    rw [Nat.mul_sub_left_distrib]; omega
  have h_nat_hi : d * ((X + H) / d - X / d) ≤ H + d := by
    rw [Nat.mul_sub_left_distrib]; omega
  have h_lo_r : (H : ℝ) ≤ (d : ℝ) * (((X + H) / d - X / d : ℕ) : ℝ) + (d : ℝ) := by
    exact_mod_cast h_nat_lo
  have h_hi_r : (d : ℝ) * (((X + H) / d - X / d : ℕ) : ℝ) ≤ (H : ℝ) + (d : ℝ) := by
    exact_mod_cast h_nat_hi
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    have h_div : (((X + H) / d - X / d : ℕ) : ℝ) ≤ ((H : ℝ) + (d : ℝ)) / (d : ℝ) := by
      rw [le_div_iff₀ hd_rpos]; linarith only [h_hi_r]
    have h_eq : ((H : ℝ) + (d : ℝ)) / (d : ℝ) = 1 + (H : ℝ) / (d : ℝ) := by
      field_simp [hd_rpos.ne']; ring
    linarith only [h_div, h_eq]
  · rw [sub_le_iff_le_add, div_le_iff₀ hd_rpos]
    linarith only [h_lo_r]

private lemma siftedCount_Ioc_lower (X H : ℕ) {D : ℝ} (hD : 1 ≤ D) {z : ℕ} (hzD : (z : ℝ) ≤ D) :
    (H : ℝ) * riMainLower D z - D ≤
      (((Finset.Ioc X (X + H)).filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)).card : ℝ) := by
  classical
  set A := Finset.Ioc X (X + H)
  have hA : ∀ m ∈ A, 0 < m := fun m hm ↦ by have := (Finset.mem_Ioc.mp hm).1; omega
  have hsift := (ri_siftedCount_bounds A hA hD hzD).1
  have h_diff_sum :
      (∑ d ∈ riLowerSet D z,
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)) -
        (H : ℝ) * riMainLower D z =
      ∑ d ∈ riLowerSet D z,
        (ArithmeticFunction.moebius d : ℝ) *
          (((A.filter (d ∣ ·)).card : ℝ) - (H : ℝ) / (d : ℝ)) := by
    unfold riMainLower
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  have h_err :
      |(∑ d ∈ riLowerSet D z,
          (ArithmeticFunction.moebius d : ℝ) *
            (((A.filter (d ∣ ·)).card : ℝ) - (H : ℝ) / (d : ℝ)))| ≤
        ((riLowerSet D z).card : ℝ) := by
    calc |(∑ d ∈ riLowerSet D z,
            (ArithmeticFunction.moebius d : ℝ) *
              (((A.filter (d ∣ ·)).card : ℝ) - (H : ℝ) / (d : ℝ)))|
        ≤ ∑ d ∈ riLowerSet D z,
            |(ArithmeticFunction.moebius d : ℝ) *
              (((A.filter (d ∣ ·)).card : ℝ) - (H : ℝ) / (d : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ riLowerSet D z, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
          have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have herr := abs_card_Ioc_filter_dvd_sub_le X H d hd1
          rw [abs_mul]
          calc |(ArithmeticFunction.moebius d : ℝ)| *
                |((A.filter (d ∣ ·)).card : ℝ) - (H : ℝ) / (d : ℝ)|
              ≤ 1 * 1 := mul_le_mul hμ herr (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = ((riLowerSet D z).card : ℝ) := by simp
  have h_card_le : ((riLowerSet D z).card : ℝ) ≤ D := by
    have h_sub : riLowerSet D z ⊆ Finset.Icc 1 ⌊D⌋₊ := Finset.filter_subset _ _
    have h1 : (riLowerSet D z).card ≤ (Finset.Icc 1 ⌊D⌋₊).card := Finset.card_le_card h_sub
    rw [Nat.card_Icc] at h1
    have h2 : (riLowerSet D z).card ≤ ⌊D⌋₊ := by omega
    exact (Nat.cast_le.mpr h2).trans (Nat.floor_le (by linarith only [hD]))
  linarith only [hsift, h_diff_sum, (abs_le.mp h_err).1, h_card_le]

private lemma siftedCount_Ioc_dvd_prime_upper (X H : ℕ) {D : ℝ} {z p : ℕ}
    (hp_prime : p.Prime) (hzp : z ≤ p) (hDp : 1 ≤ D / (p : ℝ)) (hzDp : (z : ℝ) ≤ D / (p : ℝ)) :
    ((((Finset.Ioc X (X + H)).filter (p ∣ ·)).filter (fun m ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ m)).card : ℝ) ≤
      ((H : ℝ) / (p : ℝ)) * riMainUpper (D / (p : ℝ)) z + D / (p : ℝ) := by
  classical
  set A := Finset.Ioc X (X + H)
  set A_p := (A.filter (p ∣ ·)).image (fun m ↦ m / p)
  have hp_pos : 0 < p := hp_prime.pos
  have hA_p_pos : ∀ n ∈ A_p, 0 < n := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    have hm_f := Finset.mem_filter.mp hm
    have hm_pos : 0 < m := (Finset.mem_Ioc.mp hm_f.1).1.trans_le' (Nat.zero_le _)
    have hpm : p ≤ m := Nat.le_of_dvd hm_pos hm_f.2
    exact Nat.div_pos hpm hp_pos
  have hsift := (ri_siftedCount_bounds A_p hA_p_pos hDp hzDp).2
  have h_sift_card_eq :
      ((A.filter (p ∣ ·)).filter (fun m ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ m)).card =
        (A_p.filter (fun n ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ n)).card := by
    refine Finset.card_bij (fun m _ ↦ m / p) ?_ ?_ ?_
    · intro m hm
      have hm_f := Finset.mem_filter.mp hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨m, hm_f.1, rfl⟩, ?_⟩
      intro q hq hqd
      have hqm : q ∣ m := hqd.trans (Nat.div_dvd_of_dvd (Finset.mem_filter.mp hm_f.1).2)
      exact hm_f.2 q hq hqm
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 : p * (m₁ / p) = m₁ := Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_filter.mp hm₁).1).2
      have h2 : p * (m₂ / p) = m₂ := Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_filter.mp hm₂).1).2
      rw [← h1, ← h2, heq]
    · intro n hn
      have hn_f := Finset.mem_filter.mp hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn_f.1
      have hm_f := Finset.mem_filter.mp hm
      refine ⟨m, Finset.mem_filter.mpr ⟨hm, ?_⟩, rfl⟩
      intro q hq hqm
      have hq_mem := Nat.mem_primesBelow.mp hq
      have hq_ne_p : q ≠ p := by omega
      have h_cop : Nat.Coprime q p := (hq_mem.2.coprime_iff_not_dvd).mpr fun hd ↦ by
        rcases (Nat.dvd_prime hp_prime).mp hd with rfl | rfl
        · exact Nat.not_prime_one hq_mem.2
        · exact hq_ne_p rfl
      have hm_eq : m = p * (m / p) := (Nat.mul_div_cancel' hm_f.2).symm
      rw [hm_eq] at hqm
      exact hn_f.2 q hq (h_cop.dvd_of_dvd_mul_left hqm)
  have h_dvd_card_eq : ∀ d : ℕ, 1 ≤ d →
      (A_p.filter (d ∣ ·)).card = (A.filter (p * d ∣ ·)).card := by
    intro d _
    refine Finset.card_bij (fun n _ ↦ p * n) ?_ ?_ ?_
    · intro n hn
      have hn_f := Finset.mem_filter.mp hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn_f.1
      have hm_f := Finset.mem_filter.mp hm
      have hm_eq : p * (m / p) = m := Nat.mul_div_cancel' hm_f.2
      rw [hm_eq]
      exact Finset.mem_filter.mpr ⟨hm_f.1, by rw [← hm_eq]; exact Nat.mul_dvd_mul_left p hn_f.2⟩
    · intro n₁ _ n₂ _ heq; exact Nat.mul_left_cancel hp_pos heq
    · intro m hm
      have hm_f := Finset.mem_filter.mp hm
      have hpm : p ∣ m := (dvd_mul_right p d).trans hm_f.2
      have hm_eq : p * (m / p) = m := Nat.mul_div_cancel' hpm
      refine ⟨m / p, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨m, Finset.mem_filter.mpr ⟨hm_f.1, hpm⟩, rfl⟩, ?_⟩, hm_eq⟩
      obtain ⟨k, hk⟩ := hm_f.2
      have h_eq : p * (m / p) = p * (d * k) := by rw [hm_eq, hk]; ring
      exact ⟨k, Nat.mul_left_cancel hp_pos h_eq⟩
  have h_diff_sum :
      (∑ d ∈ riUpperSet (D / (p : ℝ)) z,
          (ArithmeticFunction.moebius d : ℝ) * ((A_p.filter (d ∣ ·)).card : ℝ)) -
        ((H : ℝ) / (p : ℝ)) * riMainUpper (D / (p : ℝ)) z =
      ∑ d ∈ riUpperSet (D / (p : ℝ)) z,
        (ArithmeticFunction.moebius d : ℝ) *
          (((A_p.filter (d ∣ ·)).card : ℝ) - ((H : ℝ) / (p : ℝ)) / (d : ℝ)) := by
    unfold riMainUpper
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  have h_err :
      |(∑ d ∈ riUpperSet (D / (p : ℝ)) z,
          (ArithmeticFunction.moebius d : ℝ) *
            (((A_p.filter (d ∣ ·)).card : ℝ) - ((H : ℝ) / (p : ℝ)) / (d : ℝ)))| ≤
        ((riUpperSet (D / (p : ℝ)) z).card : ℝ) := by
    calc |(∑ d ∈ riUpperSet (D / (p : ℝ)) z,
            (ArithmeticFunction.moebius d : ℝ) *
              (((A_p.filter (d ∣ ·)).card : ℝ) - ((H : ℝ) / (p : ℝ)) / (d : ℝ)))|
        ≤ ∑ d ∈ riUpperSet (D / (p : ℝ)) z,
            |(ArithmeticFunction.moebius d : ℝ) *
              (((A_p.filter (d ∣ ·)).card : ℝ) - ((H : ℝ) / (p : ℝ)) / (d : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ riUpperSet (D / (p : ℝ)) z, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
          have hpd1 : 1 ≤ p * d := Nat.mul_pos hp_pos hd1
          have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have h_card_r : ((A_p.filter (d ∣ ·)).card : ℝ) = ((A.filter (p * d ∣ ·)).card : ℝ) := by
            exact_mod_cast h_dvd_card_eq d hd1
          have h_div_r : ((H : ℝ) / (p : ℝ)) / (d : ℝ) = (H : ℝ) / ((p * d : ℕ) : ℝ) := by
            push_cast; ring
          have herr := abs_card_Ioc_filter_dvd_sub_le X H (p * d) hpd1
          rw [← h_card_r, ← h_div_r] at herr
          rw [abs_mul]
          calc |(ArithmeticFunction.moebius d : ℝ)| *
                |((A_p.filter (d ∣ ·)).card : ℝ) - ((H : ℝ) / (p : ℝ)) / (d : ℝ)|
              ≤ 1 * 1 := mul_le_mul hμ herr (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = ((riUpperSet (D / (p : ℝ)) z).card : ℝ) := by simp
  have h_card_le : ((riUpperSet (D / (p : ℝ)) z).card : ℝ) ≤ D / (p : ℝ) := by
    have h_sub : riUpperSet (D / (p : ℝ)) z ⊆ Finset.Icc 1 ⌊D / (p : ℝ)⌋₊ := Finset.filter_subset _ _
    have h1 : (riUpperSet (D / (p : ℝ)) z).card ≤ (Finset.Icc 1 ⌊D / (p : ℝ)⌋₊).card :=
      Finset.card_le_card h_sub
    rw [Nat.card_Icc] at h1
    have h2 : (riUpperSet (D / (p : ℝ)) z).card ≤ ⌊D / (p : ℝ)⌋₊ := by omega
    exact (Nat.cast_le.mpr h2).trans (Nat.floor_le (by linarith only [hDp]))
  rw [h_sift_card_eq]
  linarith only [hsift, h_diff_sum, (abs_le.mp h_err).2, h_card_le]

/-! ### Section 2: Prime-Shell Partition & Riemann-Sum Integral Bound (`K = 200`) -/

private noncomputable def p3Integrand (t : ℝ) : ℝ :=
  (1 - (67 / 50 : ℝ) * t) / (1 - t)

private lemma continuousOn_p3Integrand {a b : ℝ} (hb : b ≤ 50 / 67) :
    ContinuousOn p3Integrand (Set.Icc a b) := by
  have h_num : Continuous (fun x : ℝ ↦ (1 : ℝ) - (67 / 50 : ℝ) * x) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have h_den : Continuous (fun x : ℝ ↦ (1 : ℝ) - x) :=
    continuous_const.sub continuous_id
  refine h_num.continuousOn.div h_den.continuousOn fun x hx ↦ ?_
  have hx_lt : x < 1 := lt_of_le_of_lt (hx.2.trans hb) (by norm_num)
  exact sub_ne_zero.mpr (ne_of_gt hx_lt)

private lemma p3Integrand_nonneg {t : ℝ} (ht_le : t ≤ 50 / 67) : 0 ≤ p3Integrand t := by
  unfold p3Integrand
  have hnum : 0 ≤ 1 - (67 / 50 : ℝ) * t := by linarith only [ht_le]
  have hden : 0 < 1 - t := by linarith only [ht_le]
  exact div_nonneg hnum hden.le

private lemma p3Integrand_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht_lt : t < 1) : p3Integrand t ≤ 1 := by
  unfold p3Integrand
  rw [div_le_one (by linarith only [ht_lt])]
  linarith only [ht0]

private lemma p3Integrand_sub_le {t₀ t₁ : ℝ} (_ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ 50 / 67) :
    0 ≤ p3Integrand t₀ - p3Integrand t₁ ∧ p3Integrand t₀ - p3Integrand t₁ ≤ 8 * (t₁ - t₀) := by
  have h1t₀ : 0 < 1 - t₀ := by linarith only [ht₀₁, ht₁]
  have h1t₁ : 0 < 1 - t₁ := by linarith only [ht₁]
  have h_eq : p3Integrand t₀ - p3Integrand t₁ =
      (17 / 50 : ℝ) * (t₁ - t₀) / ((1 - t₀) * (1 - t₁)) := by
    unfold p3Integrand
    field_simp [h1t₀.ne', h1t₁.ne']
    ring
  rw [h_eq]
  have h_prod_ge : (1 / 16 : ℝ) ≤ (1 - t₀) * (1 - t₁) := by
    have h1 : (1 / 4 : ℝ) ≤ 1 - t₁ := by linarith only [ht₁]
    have h2 : (1 / 4 : ℝ) ≤ 1 - t₀ := by linarith only [ht₀₁, ht₁]
    nlinarith only [h1, h2]
  constructor
  · exact div_nonneg (by linarith only [ht₀₁]) (mul_pos h1t₀ h1t₁).le
  · have h_num : (17 / 50 : ℝ) * (t₁ - t₀) ≤ (1 / 2 : ℝ) * (t₁ - t₀) := by linarith only [ht₀₁]
    calc (17 / 50 : ℝ) * (t₁ - t₀) / ((1 - t₀) * (1 - t₁))
        ≤ ((1 / 2 : ℝ) * (t₁ - t₀)) / (1 / 16 : ℝ) :=
          div_le_div₀ (by linarith only [ht₀₁]) h_num (by norm_num) h_prod_ge
      _ = 8 * (t₁ - t₀) := by ring

private lemma sum_sdiff_telescope_range (w : ℕ → ℕ) (hw : ∀ j, w j ≤ w (j + 1)) (g : ℕ → ℝ) (K : ℕ) :
    ∑ p ∈ (w K).primesBelow \ (w 0).primesBelow, g p =
      ∑ j ∈ Finset.range K, ∑ p ∈ (w (j + 1)).primesBelow \ (w j).primesBelow, g p := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hw0K : w 0 ≤ w K := by
      clear ih
      induction K with
      | zero => exact le_rfl
      | succ k ihk => exact ihk.trans (hw k)
    have h_union :
        (w (K + 1)).primesBelow \ (w 0).primesBelow =
          ((w K).primesBelow \ (w 0).primesBelow) ∪
            ((w (K + 1)).primesBelow \ (w K).primesBelow) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_sdiff, Nat.mem_primesBelow]
      constructor
      · rintro ⟨⟨hp_lt, hp_pr⟩, hnot⟩
        by_cases hK : p < w K
        · exact Or.inl ⟨⟨hK, hp_pr⟩, hnot⟩
        · exact Or.inr ⟨⟨hp_lt, hp_pr⟩, fun h ↦ hK h.1⟩
      · rintro (⟨⟨hp_lt, hp_pr⟩, hnot⟩ | ⟨⟨hp_lt, hp_pr⟩, hnot⟩)
        · exact ⟨⟨hp_lt.trans_le (hw K), hp_pr⟩, hnot⟩
        · refine ⟨⟨hp_lt, hp_pr⟩, fun h ↦ hnot ⟨h.1.trans_le hw0K, h.2⟩⟩
    have h_disj :
        Disjoint ((w K).primesBelow \ (w 0).primesBelow)
          ((w (K + 1)).primesBelow \ (w K).primesBelow) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_sdiff.mp hp2).2 (Finset.mem_sdiff.mp hp1).1
    rw [Finset.sum_range_succ, ← ih, h_union, Finset.sum_union h_disj]

private lemma riemann_p3_step_integral {t₀ t₁ : ℝ} (ht₀ : 50 / 199 ≤ t₀) (ht₀₁ : t₀ ≤ t₁)
    (ht₁ : t₁ ≤ 50 / 67) :
    p3Integrand t₀ * Real.log (t₁ / t₀) ≤
      (∫ t in t₀..t₁, p3Integrand t * (1 / t)) +
        (8 * (t₁ - t₀) / (50 / 199 : ℝ)) * (t₁ - t₀) := by
  have ht₀_pos : 0 < t₀ := by linarith only [ht₀]
  have ht₁_pos : 0 < t₁ := by linarith only [ht₀, ht₀₁]
  have h_log_eq : Real.log (t₁ / t₀) = ∫ t in t₀..t₁, (1 / t) := by
    have h := integral_inv_of_pos ht₀_pos ht₁_pos
    simpa only [one_div] using h.symm
  have h_lhs_eq : p3Integrand t₀ * ∫ t in t₀..t₁, (1 / t) =
      ∫ t in t₀..t₁, p3Integrand t₀ * (1 / t) :=
    (intervalIntegral.integral_const_mul (p3Integrand t₀) (fun t : ℝ ↦ 1 / t)).symm
  have h_cont1 : ContinuousOn (fun t : ℝ ↦ p3Integrand t₀ * (1 / t)) (Set.Icc t₀ t₁) :=
    continuousOn_const.mul (continuousOn_const.div continuousOn_id fun t ht ↦
      by linarith only [ht.1, ht₀])
  have h_cont2 : ContinuousOn (fun t : ℝ ↦ p3Integrand t * (1 / t)) (Set.Icc t₀ t₁) :=
    (continuousOn_p3Integrand ht₁).mul (continuousOn_const.div continuousOn_id fun t ht ↦
      by linarith only [ht.1, ht₀])
  have hi1 := h_cont1.intervalIntegrable_of_Icc (μ := volume) ht₀₁
  have hi2 := h_cont2.intervalIntegrable_of_Icc (μ := volume) ht₀₁
  have h_sub_eq :
      (∫ t in t₀..t₁, p3Integrand t₀ * (1 / t)) - (∫ t in t₀..t₁, p3Integrand t * (1 / t)) =
        ∫ t in t₀..t₁, (p3Integrand t₀ * (1 / t) - p3Integrand t * (1 / t)) :=
    (intervalIntegral.integral_sub hi1 hi2).symm
  have h_mono :
      ∫ t in t₀..t₁, (p3Integrand t₀ * (1 / t) - p3Integrand t * (1 / t)) ≤
        ∫ _ in t₀..t₁, (8 * (t₁ - t₀) / (50 / 199 : ℝ)) := by
    refine intervalIntegral.integral_mono_on ht₀₁ (hi1.sub hi2)
      (_root_.intervalIntegrable_const (c := 8 * (t₁ - t₀) / (50 / 199 : ℝ)) (μ := volume)) fun t ht ↦ ?_
    have h_sub_le := p3Integrand_sub_le (by linarith only [ht₀]) ht.1 (ht.2.trans ht₁)
    have h_diff2 : p3Integrand t₀ - p3Integrand t ≤ 8 * (t₁ - t₀) := by
      linarith only [h_sub_le.2, ht.2]
    have h_inv : 1 / t ≤ 1 / (50 / 199 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (ht₀.trans ht.1)
    calc p3Integrand t₀ * (1 / t) - p3Integrand t * (1 / t)
        = (p3Integrand t₀ - p3Integrand t) * (1 / t) := by ring
      _ ≤ (8 * (t₁ - t₀)) * (1 / (50 / 199 : ℝ)) :=
          mul_le_mul h_diff2 h_inv (div_nonneg zero_le_one (by linarith only [ht₀, ht.1]))
            (by linarith only [ht₀₁])
      _ = 8 * (t₁ - t₀) / (50 / 199 : ℝ) := by ring
  rw [intervalIntegral.integral_const, smul_eq_mul] at h_mono
  rw [h_log_eq, h_lhs_eq]
  linarith only [h_sub_eq, h_mono,
    show (t₁ - t₀) * (8 * (t₁ - t₀) / (50 / 199 : ℝ)) =
      (8 * (t₁ - t₀) / (50 / 199 : ℝ)) * (t₁ - t₀) by ring]

private lemma sum_integral_adjacent_range (f : ℝ → ℝ) (t : ℕ → ℝ) (K : ℕ)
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

private lemma riemann_p3_shell_bound_core {C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      |(∑ p ∈ z.primesBelow \ w.primesBelow, (1 / (p : ℝ))) -
          Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))| ≤ C / Real.log (w : ℝ))
    {D : ℝ} (hD_gt1 : 1 < D) (hD_log : max 300 (1000 * 200 * (16 + 4 * C)) ≤ Real.log D)
    {z y_nat : ℕ} (hz_ge : (2000 : ℝ) ≤ (z : ℝ))
    (hz_ub : (z : ℝ) ≤ D ^ (50 / 199 : ℝ)) (hy_ub : (y_nat : ℝ) ≤ D ^ (50 / 67 : ℝ))
    (t : ℕ → ℝ) (ht_ge_a : ∀ j : ℕ, 50 / 199 ≤ t j) (ht_mono : ∀ j : ℕ, t j ≤ t (j + 1))
    (ht_le_b : ∀ j : ℕ, j ≤ 200 → t j ≤ 50 / 67)
    (ht0_eq : t 0 = 50 / 199) (ht200_eq : t 200 = 50 / 67)
    (ht_step : ∀ j : ℕ, t (j + 1) - t j = (50 / 67 - 50 / 199) / 200)
    (w : ℕ → ℕ) (hw_mono : ∀ j : ℕ, w j ≤ w (j + 1)) (hw_ge2 : ∀ j : ℕ, 2 ≤ w j)
    (hw_lb : ∀ j : ℕ, D ^ t j < (w j : ℝ)) (hw_ub : ∀ j : ℕ, (w j : ℝ) ≤ D ^ t j + 1)
    (hw0_eq : w 0 = z + 1) (hw200_eq : w 200 = y_nat + 1) :
    ∑ p ∈ (y_nat + 1).primesBelow \ z.primesBelow,
        p3Integrand (Real.log (p : ℝ) / Real.log D) * (1 / (p : ℝ)) ≤
      ((67 / 50 : ℝ) * Real.log ((199 / 50 : ℝ) / (67 / 50 : ℝ)) -
        ((67 / 50 : ℝ) - 1) * Real.log (((199 / 50 : ℝ) - 1) / ((67 / 50 : ℝ) - 1))) + 5 / 100 := by
  have hD_pos : 0 < D := by linarith only [hD_gt1]
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  have hlogD_300 : 300 ≤ Real.log D := (le_max_left _ _).trans hD_log
  have hlogD_big : 1000 * 200 * (16 + 4 * C) ≤ Real.log D := (le_max_right _ _).trans hD_log
  have hz_ge2000 : 2000 ≤ z := by exact_mod_cast hz_ge
  have hz_pos : (0 : ℝ) < (z : ℝ) := by linarith only [hz_ge]
  have h_sub_insert :
      (y_nat + 1).primesBelow \ z.primesBelow ⊆
        insert z ((w 200).primesBelow \ (w 0).primesBelow) := by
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
      · rw [hw200_eq]; exact Nat.mem_primesBelow.mpr ⟨hp_lt, hp_pr⟩
      · rw [hw0_eq]; intro h; exact absurd (Nat.mem_primesBelow.mp h).1 (by omega)
  have h_term_nn : ∀ p ∈ insert z ((w 200).primesBelow \ (w 0).primesBelow),
      0 ≤ p3Integrand (Real.log (p : ℝ) / Real.log D) * (1 / (p : ℝ)) := by
    intro p hp
    have hp_le_y : (p : ℝ) ≤ D ^ (50 / 67 : ℝ) := by
      rcases Finset.mem_insert.mp hp with rfl | hp_sdiff
      · exact hz_ub.trans (Real.rpow_le_rpow_of_exponent_le hD_gt1.le (by norm_num))
      · have hp_lt : p < w 200 := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp_sdiff).1).1
        rw [hw200_eq] at hp_lt
        exact (by exact_mod_cast Nat.lt_succ_iff.mp hp_lt : (p : ℝ) ≤ (y_nat : ℝ)).trans hy_ub
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      rcases Finset.mem_insert.mp hp with rfl | hp_sdiff
      · exact hz_pos
      · exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp_sdiff).1).2.pos
    have htp_le : Real.log (p : ℝ) / Real.log D ≤ 50 / 67 := by
      rw [div_le_iff₀ hlogD_pos]
      calc Real.log (p : ℝ) ≤ Real.log (D ^ (50 / 67 : ℝ)) := Real.log_le_log hp_pos hp_le_y
        _ = (50 / 67 : ℝ) * Real.log D := Real.log_rpow hD_pos _
    exact mul_nonneg (p3Integrand_nonneg htp_le) (by positivity)
  have h_split_z :
      ∑ p ∈ (y_nat + 1).primesBelow \ z.primesBelow,
          p3Integrand (Real.log (p : ℝ) / Real.log D) * (1 / (p : ℝ)) ≤
        p3Integrand (Real.log (z : ℝ) / Real.log D) * (1 / (z : ℝ)) +
          ∑ p ∈ (w 200).primesBelow \ (w 0).primesBelow,
            p3Integrand (Real.log (p : ℝ) / Real.log D) * (1 / (p : ℝ)) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg h_sub_insert fun p hp _ ↦ h_term_nn p hp
    have hz_not_mem : z ∉ (w 200).primesBelow \ (w 0).primesBelow := by
      intro hmem
      have h_mem_w0 := (Finset.mem_sdiff.mp hmem).2
      rw [hw0_eq] at h_mem_w0
      have hz_lt : z < z + 1 := Nat.lt_succ_self z
      exact absurd (Finset.mem_sdiff.mp hmem).1 (by
        intro h_pr
        exact h_mem_w0 (Nat.mem_primesBelow.mpr ⟨hz_lt, (Nat.mem_primesBelow.mp h_pr).2⟩))
    rw [Finset.sum_insert hz_not_mem] at h1
    exact h1
  have hz_term_le : p3Integrand (Real.log (z : ℝ) / Real.log D) * (1 / (z : ℝ)) ≤ 1 / 1000 := by
    have htz_le : Real.log (z : ℝ) / Real.log D ≤ 50 / 199 := by
      rw [div_le_iff₀ hlogD_pos]
      calc Real.log (z : ℝ) ≤ Real.log (D ^ (50 / 199 : ℝ)) := Real.log_le_log hz_pos hz_ub
        _ = (50 / 199 : ℝ) * Real.log D := Real.log_rpow hD_pos _
    have htz_nn : 0 ≤ Real.log (z : ℝ) / Real.log D :=
      div_nonneg (Real.log_nonneg (by linarith only [hz_ge])) hlogD_pos.le
    have hf_le1 : p3Integrand (Real.log (z : ℝ) / Real.log D) ≤ 1 :=
      p3Integrand_le_one htz_nn (by linarith only [htz_le])
    have h1_z : 1 / (z : ℝ) ≤ 1 / 2000 :=
      one_div_le_one_div_of_le (by norm_num) hz_ge
    calc p3Integrand (Real.log (z : ℝ) / Real.log D) * (1 / (z : ℝ))
        ≤ 1 * (1 / 2000 : ℝ) := mul_le_mul hf_le1 h1_z (by positivity) zero_le_one
      _ ≤ 1 / 1000 := by norm_num
  have h_shell_sum :
      ∑ p ∈ (w 200).primesBelow \ (w 0).primesBelow,
          p3Integrand (Real.log (p : ℝ) / Real.log D) * (1 / (p : ℝ)) ≤
        ∑ j ∈ Finset.range 200,
          p3Integrand (t j) * ∑ p ∈ (w (j + 1)).primesBelow \ (w j).primesBelow, (1 / (p : ℝ)) := by
    rw [sum_sdiff_telescope_range w hw_mono _ 200]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt : j < 200 := Finset.mem_range.mp hj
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
    have hp_le_y : (p : ℝ) ≤ D ^ (50 / 67 : ℝ) := by
      have hw_le_200 : w (j + 1) ≤ w 200 := monotone_nat_of_le_succ hw_mono (by omega : j + 1 ≤ 200)
      have hp_lt_200 : p < y_nat + 1 := hw200_eq ▸ (hp_lt_w1.trans_le hw_le_200)
      have hp_le_fl : (p : ℝ) ≤ (y_nat : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hp_lt_200
      exact hp_le_fl.trans hy_ub
    have htp_ge : t j ≤ Real.log (p : ℝ) / Real.log D := by
      rw [le_div_iff₀ hlogD_pos]
      calc t j * Real.log D = Real.log (D ^ t j) := (Real.log_rpow hD_pos _).symm
        _ ≤ Real.log (p : ℝ) := Real.log_le_log (by positivity) hp_gt_pow.le
    have htp_le : Real.log (p : ℝ) / Real.log D ≤ 50 / 67 := by
      rw [div_le_iff₀ hlogD_pos]
      calc Real.log (p : ℝ) ≤ Real.log (D ^ (50 / 67 : ℝ)) := Real.log_le_log hp_pos hp_le_y
        _ = (50 / 67 : ℝ) * Real.log D := Real.log_rpow hD_pos _
    have h_sub := (p3Integrand_sub_le (by linarith only [ht_ge_a j]) htp_ge htp_le).1
    have h_f : p3Integrand (Real.log (p : ℝ) / Real.log D) ≤ p3Integrand (t j) := by linarith only [h_sub]
    exact mul_le_mul_of_nonneg_right h_f (by positivity)
  have h_shell_mert :
      ∑ j ∈ Finset.range 200,
          p3Integrand (t j) * ∑ p ∈ (w (j + 1)).primesBelow \ (w j).primesBelow, (1 / (p : ℝ)) ≤
        ∑ j ∈ Finset.range 200,
          (p3Integrand (t j) * Real.log (t (j + 1) / t j) + (16 + 4 * C) / Real.log D) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt : j < 200 := Finset.mem_range.mp hj
    have ht_j_pos : 0 < t j := by linarith only [ht_ge_a j]
    have ht_j1_pos : 0 < t (j + 1) := by linarith only [ht_ge_a (j + 1)]
    have h_mert := hC (w j) (w (j + 1)) (hw_ge2 j) (hw_mono j)
    have h_sum_le := (abs_le.mp h_mert).2
    have h_wj_pos : (0 : ℝ) < (w j : ℝ) := by exact_mod_cast (by have := hw_ge2 j; omega : 0 < w j)
    have h_wj1_pos : (0 : ℝ) < (w (j + 1) : ℝ) := by exact_mod_cast (by have := hw_ge2 (j + 1); omega : 0 < w (j + 1))
    have h_wj_lb : t j * Real.log D ≤ Real.log (w j : ℝ) := by
      calc t j * Real.log D = Real.log (D ^ t j) := (Real.log_rpow hD_pos _).symm
        _ ≤ Real.log (w j : ℝ) := Real.log_le_log (by positivity) (hw_lb j).le
    have h_wj_lb_a : (50 / 199 : ℝ) * Real.log D ≤ Real.log (w j : ℝ) :=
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
    have h_f_nn : 0 ≤ p3Integrand (t j) := p3Integrand_nonneg (ht_le_b j (by omega))
    have h_f_le1 : p3Integrand (t j) ≤ 1 :=
      p3Integrand_le_one (by linarith only [ht_j_pos]) (by linarith only [ht_le_b j (by omega)])
    have h_sum_ub :
        ∑ p ∈ (w (j + 1)).primesBelow \ (w j).primesBelow, (1 / (p : ℝ)) ≤
          Real.log (t (j + 1) / t j) + (16 + 4 * C) / Real.log D := by
      linarith only [h_sum_le, h_log_ratio, h_C_term,
        show (16 + 4 * C) / Real.log D = 16 / Real.log D + 4 * C / Real.log D by ring]
    have h_mul := mul_le_mul_of_nonneg_left h_sum_ub h_f_nn
    have h_err_mul : p3Integrand (t j) * ((16 + 4 * C) / Real.log D) ≤ (16 + 4 * C) / Real.log D := by
      exact mul_le_of_le_one_left (by positivity) h_f_le1
    linarith only [h_mul, h_err_mul]
  have h_riem :
      ∑ j ∈ Finset.range 200, p3Integrand (t j) * Real.log (t (j + 1) / t j) ≤
        (∫ x in (50 / 199 : ℝ)..(50 / 67 : ℝ), p3Integrand x * (1 / x)) + 4 / 100 := by
    have h_steps :
        ∑ j ∈ Finset.range 200, p3Integrand (t j) * Real.log (t (j + 1) / t j) ≤
          ∑ j ∈ Finset.range 200,
            ((∫ x in t j..t (j + 1), p3Integrand x * (1 / x)) +
              (8 * (t (j + 1) - t j) / (50 / 199 : ℝ)) * (t (j + 1) - t j)) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_lt : j < 200 := Finset.mem_range.mp hj
      exact riemann_p3_step_integral (ht_ge_a j) (ht_mono j) (ht_le_b (j + 1) (by omega))
    have h_int_cont : ContinuousOn (fun x : ℝ ↦ p3Integrand x * (1 / x)) (Set.Icc (t 0) (t 200)) :=
      (continuousOn_p3Integrand (ht200_eq ▸ le_rfl)).mul
        (continuousOn_const.div continuousOn_id fun x hx ↦ by linarith only [hx.1, ht0_eq])
    have h_all_int := h_int_cont.intervalIntegrable_of_Icc (μ := volume) (by linarith only [ht0_eq, ht200_eq])
    have h_j_int : ∀ j : ℕ, j < 200 →
        IntervalIntegrable (fun x : ℝ ↦ p3Integrand x * (1 / x)) volume (t j) (t (j + 1)) := by
      intro j hj
      exact h_all_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by linarith only [ht0_eq, ht200_eq])]; exact ⟨ht0_eq ▸ ht_ge_a j, (ht_mono j).trans (ht200_eq ▸ ht_le_b (j + 1) (by omega))⟩)
        (by rw [Set.uIcc_of_le (by linarith only [ht0_eq, ht200_eq])]; exact ⟨(ht0_eq ▸ ht_ge_a j).trans (ht_mono j), ht200_eq ▸ ht_le_b (j + 1) (by omega)⟩))
    have h_adj := (sum_integral_adjacent_range (fun x : ℝ ↦ p3Integrand x * (1 / x)) t 200 h_j_int).2
    rw [ht0_eq, ht200_eq] at h_adj
    have h_step_sum :
        ∑ j ∈ Finset.range 200,
            ((∫ x in t j..t (j + 1), p3Integrand x * (1 / x)) +
              (8 * (t (j + 1) - t j) / (50 / 199 : ℝ)) * (t (j + 1) - t j)) =
          (∫ x in (50 / 199 : ℝ)..(50 / 67 : ℝ), p3Integrand x * (1 / x)) +
            ∑ j ∈ Finset.range 200, (8 * (t (j + 1) - t j) / (50 / 199 : ℝ)) * (t (j + 1) - t j) := by
      rw [Finset.sum_add_distrib, h_adj]
    have h_err_riem :
        ∑ j ∈ Finset.range 200, (8 * (t (j + 1) - t j) / (50 / 199 : ℝ)) * (t (j + 1) - t j) ≤
          4 / 100 := by
      have h_each : ∀ j ∈ Finset.range 200,
          (8 * (t (j + 1) - t j) / (50 / 199 : ℝ)) * (t (j + 1) - t j) ≤ (4 / 100 : ℝ) / 200 := by
        intro j _
        rw [ht_step j]
        norm_num
      calc ∑ j ∈ Finset.range 200, (8 * (t (j + 1) - t j) / (50 / 199 : ℝ)) * (t (j + 1) - t j)
          ≤ ∑ _ ∈ Finset.range 200, ((4 / 100 : ℝ) / 200) := Finset.sum_le_sum h_each
        _ = 4 / 100 := by simp; norm_num
    linarith only [h_steps, h_step_sum, h_err_riem]
  have h_log_err_sum :
      ∑ j ∈ Finset.range 200, ((16 + 4 * C) / Real.log D) ≤ 1 / 1000 := by
    have h1 : (200 : ℝ) * ((16 + 4 * C) / Real.log D) ≤ 1 / 1000 := by
      rw [show (200 : ℝ) * ((16 + 4 * C) / Real.log D) = (200 * (16 + 4 * C)) / Real.log D by ring,
        div_le_iff₀ hlogD_pos]
      linarith only [hlogD_big]
    have h2 : ∑ _ ∈ Finset.range 200, ((16 + 4 * C) / Real.log D) =
        (200 : ℝ) * ((16 + 4 * C) / Real.log D) := by simp
    linarith only [h1, h2]
  have h_int_eq :
      ∫ x in (50 / 199 : ℝ)..(50 / 67 : ℝ), p3Integrand x * (1 / x) =
        (67 / 50 : ℝ) * Real.log ((199 / 50 : ℝ) / (67 / 50 : ℝ)) -
          ((67 / 50 : ℝ) - 1) * Real.log (((199 / 50 : ℝ) - 1) / ((67 / 50 : ℝ) - 1)) := by
    have h_ex := richert_integral_exact_and_brackets.1 (67 / 50) (199 / 50) (by norm_num) (by norm_num)
    have h_a : (1 / (199 / 50 : ℝ)) = 50 / 199 := by norm_num
    have h_b : (1 / (67 / 50 : ℝ)) = 50 / 67 := by norm_num
    rw [h_a, h_b] at h_ex
    rw [← h_ex]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    unfold p3Integrand; ring
  have h_sum_split :
      ∑ j ∈ Finset.range 200,
          (p3Integrand (t j) * Real.log (t (j + 1) / t j) + (16 + 4 * C) / Real.log D) =
        ∑ j ∈ Finset.range 200, p3Integrand (t j) * Real.log (t (j + 1) / t j) +
          ∑ j ∈ Finset.range 200, ((16 + 4 * C) / Real.log D) := Finset.sum_add_distrib
  linarith only [h_split_z, hz_term_le, h_shell_sum, h_shell_mert, h_sum_split, h_riem,
    h_log_err_sum, h_int_eq]

private lemma riemann_p3_shell_bound {C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      |(∑ p ∈ z.primesBelow \ w.primesBelow, (1 / (p : ℝ))) -
          Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))| ≤ C / Real.log (w : ℝ))
    {D : ℝ} (hD_gt1 : 1 < D) (hD_log : max 300 (1000 * 200 * (16 + 4 * C)) ≤ Real.log D)
    (hz_ge : (2000 : ℝ) ≤ (⌊D ^ (50 / 199 : ℝ)⌋₊ : ℝ)) :
    ∑ p ∈ (⌊D ^ (50 / 67 : ℝ)⌋₊ + 1).primesBelow \ (⌊D ^ (50 / 199 : ℝ)⌋₊).primesBelow,
        p3Integrand (Real.log (p : ℝ) / Real.log D) * (1 / (p : ℝ)) ≤
      ((67 / 50 : ℝ) * Real.log ((199 / 50 : ℝ) / (67 / 50 : ℝ)) -
        ((67 / 50 : ℝ) - 1) * Real.log (((199 / 50 : ℝ) - 1) / ((67 / 50 : ℝ) - 1))) + 5 / 100 := by
  let t : ℕ → ℝ := fun j ↦ (50 / 199 : ℝ) + (j : ℝ) * (((50 / 67 : ℝ) - 50 / 199) / 200)
  let w : ℕ → ℕ := fun j ↦ ⌊D ^ t j⌋₊ + 1
  have ht_mono : ∀ j : ℕ, t j ≤ t (j + 1) := fun j ↦ by dsimp [t]; push_cast; norm_num
  have ht_ge_a : ∀ j : ℕ, 50 / 199 ≤ t j := fun j ↦ by
    dsimp [t]; have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; nlinarith only [hj]
  have ht_le_b : ∀ j : ℕ, j ≤ 200 → t j ≤ 50 / 67 := fun j hj ↦ by
    dsimp [t]
    have hjr : (j : ℝ) ≤ 200 := by exact_mod_cast hj
    nlinarith only [hjr]
  have ht0_eq : t 0 = 50 / 199 := by simp [t]
  have ht200_eq : t 200 = 50 / 67 := by dsimp [t]; norm_num
  have ht_step : ∀ j : ℕ, t (j + 1) - t j = (50 / 67 - 50 / 199) / 200 := fun j ↦ by
    dsimp [t]; push_cast; ring
  have hw_mono : ∀ j : ℕ, w j ≤ w (j + 1) := fun j ↦ by
    dsimp [w]
    exact Nat.succ_le_succ (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hD_gt1.le (ht_mono j)))
  have hw_ge2 : ∀ j : ℕ, 2 ≤ w j := fun j ↦ by
    have h1 : D ^ (50 / 199 : ℝ) ≤ D ^ t j := Real.rpow_le_rpow_of_exponent_le hD_gt1.le (ht_ge_a j)
    have h2 : (2000 : ℝ) ≤ D ^ (50 / 199 : ℝ) := by
      have hfl : (⌊D ^ (50 / 199 : ℝ)⌋₊ : ℝ) ≤ D ^ (50 / 199 : ℝ) := Nat.floor_le (by positivity)
      linarith only [hz_ge, hfl]
    have h4 : 1 ≤ ⌊D ^ t j⌋₊ := Nat.le_floor (by norm_num; linarith only [h1, h2])
    dsimp [w]; omega
  exact riemann_p3_shell_bound_core hC_pos hC hD_gt1 hD_log hz_ge
    (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
    t ht_ge_a ht_mono ht_le_b ht0_eq ht200_eq ht_step w hw_mono hw_ge2
    (fun j ↦ by dsimp [w]; push_cast; exact Nat.lt_floor_add_one _)
    (fun j ↦ by dsimp [w]; push_cast; linarith only [Nat.floor_le (by positivity : 0 ≤ D ^ t j)])
    (by simp [w, ht0_eq]) (by simp [w, ht200_eq])

private lemma p3_prime_inv_sum_le_two {C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      |(∑ p ∈ z.primesBelow \ w.primesBelow, (1 / (p : ℝ))) -
          Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))| ≤ C / Real.log (w : ℝ))
    {D : ℝ} (hD_gt1 : 1 < D) (hD_log : max 300 (1000 * 200 * (16 + 4 * C)) ≤ Real.log D)
    (hz_ge : (2000 : ℝ) ≤ (⌊D ^ (50 / 199 : ℝ)⌋₊ : ℝ)) :
    ∑ p ∈ (⌊D ^ (50 / 67 : ℝ)⌋₊ + 1).primesBelow \ (⌊D ^ (50 / 199 : ℝ)⌋₊).primesBelow,
        (1 / (p : ℝ)) ≤ 2 := by
  have hD_pos : 0 < D := by linarith only [hD_gt1]
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  have hlogD_300 : 300 ≤ Real.log D := (le_max_left _ _).trans hD_log
  have hlogD_big : 1000 * 200 * (16 + 4 * C) ≤ Real.log D := (le_max_right _ _).trans hD_log
  set z := ⌊D ^ (50 / 199 : ℝ)⌋₊
  set y_nat := ⌊D ^ (50 / 67 : ℝ)⌋₊
  have hz_ge2000 : 2000 ≤ z := by exact_mod_cast hz_ge
  have hz_ge2 : 2 ≤ z := by omega
  have hz_pos : (0 : ℝ) < (z : ℝ) := by linarith only [hz_ge]
  have h_rpow_le : D ^ (50 / 199 : ℝ) ≤ D ^ (50 / 67 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hD_gt1.le (by norm_num)
  have hzy : z ≤ y_nat + 1 := Nat.le_succ_of_le (Nat.floor_mono h_rpow_le)
  have h_mert := (abs_le.mp (hC z (y_nat + 1) hz_ge2 hzy)).2
  have h_log_z_lb : (50 / 199 : ℝ) * Real.log D - 1 / 2000 ≤ Real.log (z : ℝ) := by
    have hD199_pos : 0 < D ^ (50 / 199 : ℝ) := by positivity
    have h_lt : D ^ (50 / 199 : ℝ) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
    have h_sub : Real.log (D ^ (50 / 199 : ℝ)) - Real.log (z : ℝ) ≤ 1 / (z : ℝ) := by
      rw [← Real.log_div hD199_pos.ne' hz_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hD199_pos hz_pos)
      have h2 : D ^ (50 / 199 : ℝ) / (z : ℝ) - 1 ≤ 1 / (z : ℝ) := by
        rw [div_sub_one hz_pos.ne']; exact div_le_div_of_nonneg_right (by linarith only [h_lt]) hz_pos.le
      linarith only [h1, h2]
    rw [Real.log_rpow hD_pos] at h_sub
    have h1_z : 1 / (z : ℝ) ≤ 1 / 2000 := one_div_le_one_div_of_le (by norm_num) hz_ge
    linarith only [h_sub, h1_z]
  have h_log_z_pos : 0 < Real.log (z : ℝ) := by linarith only [h_log_z_lb, hlogD_300]
  have h_log_y1_ub : Real.log ((y_nat + 1 : ℕ) : ℝ) ≤ 1 + (50 / 67 : ℝ) * Real.log D := by
    have h_pow1 : 1 ≤ D ^ (50 / 67 : ℝ) := Real.one_le_rpow hD_gt1.le (by norm_num)
    have h_ub : ((y_nat + 1 : ℕ) : ℝ) ≤ 2 * D ^ (50 / 67 : ℝ) := by
      have hfl : (y_nat : ℝ) ≤ D ^ (50 / 67 : ℝ) := Nat.floor_le (by positivity)
      push_cast; linarith only [hfl, h_pow1]
    have h_pos : (0 : ℝ) < ((y_nat + 1 : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_log h_pos h_ub
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hD_pos] at h1
    linarith only [h1, Real.log_two_lt_d9]
  have h_ratio_le3 : Real.log ((y_nat + 1 : ℕ) : ℝ) / Real.log (z : ℝ) ≤ 3 := by
    rw [div_le_iff₀ h_log_z_pos]; linarith only [h_log_y1_ub, h_log_z_lb, hlogD_300]
  have h_log_ratio_le : Real.log (Real.log ((y_nat + 1 : ℕ) : ℝ) / Real.log (z : ℝ)) ≤ 11 / 10 := by
    have h_y1_ge2 : (2 : ℝ) ≤ ((y_nat + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ y_nat + 1)
    have h_logy1_pos : 0 < Real.log ((y_nat + 1 : ℕ) : ℝ) := Real.log_pos (by linarith only [h_y1_ge2])
    have h1 := Real.log_le_log (div_pos h_logy1_pos h_log_z_pos) h_ratio_le3
    linarith only [h1, Real.log_three_lt_d9]
  have h_C_le : C / Real.log (z : ℝ) ≤ 1 / 10 := by
    have h1 : (50 / 199 : ℝ) * Real.log D - 1 / 2000 ≥ 10 * C := by linarith only [hlogD_big, hC_pos]
    rw [div_le_iff₀ h_log_z_pos]; linarith only [h_log_z_lb, h1]
  linarith only [h_mert, h_log_ratio_le, h_C_le]

/-! ### Section 3: Proof of `A2_03.1` and `A2_03.2` -/

private lemma p3_main_term_lower {C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      |(∑ p ∈ z.primesBelow \ w.primesBelow, (1 / (p : ℝ))) -
          Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))| ≤ C / Real.log (w : ℝ))
    {Z₀ : ℕ}
    (h_bar : ∀ z : ℕ, Z₀ ≤ z → ∀ D : ℝ,
      ((z : ℝ) ≤ D →
        riMainUpper D z ≤ mertensProd z * (riPhiUpper (Real.log D / Real.log (z : ℝ)) + 1 / 100)) ∧
      ((z : ℝ) ^ 2 ≤ D →
        mertensProd z * (riPhiLower (Real.log D / Real.log (z : ℝ)) - 1 / 100) ≤ riMainLower D z))
    {D : ℝ} (hD_gt1 : 1 < D) (hD_log : max 300 (1000 * 200 * (16 + 4 * C)) ≤ Real.log D)
    (hz_ge2000 : (2000 : ℝ) ≤ (⌊D ^ (50 / 199 : ℝ)⌋₊ : ℝ))
    (hz_Z₀ : Z₀ ≤ ⌊D ^ (50 / 199 : ℝ)⌋₊) :
    (1 / 4 : ℝ) * mertensProd (⌊D ^ (50 / 199 : ℝ)⌋₊) ≤
      riMainLower D (⌊D ^ (50 / 199 : ℝ)⌋₊) -
        (5000 / 6523 : ℝ) *
          ∑ p ∈ (⌊D ^ (50 / 67 : ℝ)⌋₊ + 1).primesBelow \ (⌊D ^ (50 / 199 : ℝ)⌋₊).primesBelow,
            (1 - Real.log (p : ℝ) / Real.log (D ^ (50 / 67 : ℝ))) *
              (riMainUpper (D / (p : ℝ)) (⌊D ^ (50 / 199 : ℝ)⌋₊) / (p : ℝ)) := by
  have hD_pos : 0 < D := by linarith only [hD_gt1]
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  have hlogD_300 : 300 ≤ Real.log D := (le_max_left _ _).trans hD_log
  set z := ⌊D ^ (50 / 199 : ℝ)⌋₊
  set y := D ^ (50 / 67 : ℝ)
  set S := (Nat.floor y + 1).primesBelow \ z.primesBelow
  have hy_gt1 : 1 < y := Real.one_lt_rpow hD_gt1 (by norm_num)
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy_gt1
  have hlogy_eq : Real.log y = (50 / 67 : ℝ) * Real.log D := Real.log_rpow hD_pos _
  have hz_ge2000_nat : 2000 ≤ z := by exact_mod_cast hz_ge2000
  have hz_pos : (0 : ℝ) < (z : ℝ) := by linarith only [hz_ge2000]
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by linarith only [hz_ge2000])
  have hz_ub : (z : ℝ) ≤ D ^ (50 / 199 : ℝ) := Nat.floor_le (by positivity)
  have hz2_le_D : (z : ℝ) ^ 2 ≤ D := by
    calc (z : ℝ) ^ 2 ≤ (D ^ (50 / 199 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ hz_pos.le hz_ub 2
      _ = D ^ ((100 / 199 : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
      _ ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD_gt1.le (by norm_num)
      _ = D := Real.rpow_one D
  have hs₀_ge_v : (199 / 50 : ℝ) ≤ Real.log D / Real.log (z : ℝ) := by
    rw [le_div_iff₀ hlogz_pos]
    have h1 : Real.log (z : ℝ) ≤ (50 / 199 : ℝ) * Real.log D := by
      calc Real.log (z : ℝ) ≤ Real.log (D ^ (50 / 199 : ℝ)) := Real.log_le_log hz_pos hz_ub
        _ = (50 / 199 : ℝ) * Real.log D := Real.log_rpow hD_pos _
    linarith only [h1]
  have hs₀_le_399 : Real.log D / Real.log (z : ℝ) ≤ 399 / 100 := by
    have hD199_pos : 0 < D ^ (50 / 199 : ℝ) := by positivity
    have h_lt : D ^ (50 / 199 : ℝ) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
    have h_sub : Real.log (D ^ (50 / 199 : ℝ)) - Real.log (z : ℝ) ≤ 1 / (z : ℝ) := by
      rw [← Real.log_div hD199_pos.ne' hz_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hD199_pos hz_pos)
      have h2 : D ^ (50 / 199 : ℝ) / (z : ℝ) - 1 ≤ 1 / (z : ℝ) := by
        rw [div_sub_one hz_pos.ne']; exact div_le_div_of_nonneg_right (by linarith only [h_lt]) hz_pos.le
      linarith only [h1, h2]
    rw [Real.log_rpow hD_pos] at h_sub
    have h1_z : 1 / (z : ℝ) ≤ 1 / 2000 := one_div_le_one_div_of_le (by norm_num) hz_ge2000
    have h_lb : (399 / 100 : ℝ) * Real.log (z : ℝ) ≥ Real.log D := by linarith only [h_sub, h1_z, hlogD_300]
    exact (div_le_iff₀ hlogz_pos).mpr (by linarith only [h_lb])
  have h_Vz_pos : 0 < mertensProd z := mertensProd_pos_buchstab_and_ri_sandwich.1 z
  have h_low_bar : mertensProd z * (riPhiLower (199 / 50 : ℝ) - 1 / 100) ≤ riMainLower D z := by
    have h1 := (h_bar z hz_Z₀ D).2 hz2_le_D
    have hL_mono := riPhi_continuous_mono_and_range.2.2.2.2.1
    have h_m : riPhiLower (199 / 50 : ℝ) ≤ riPhiLower (Real.log D / Real.log (z : ℝ)) :=
      hL_mono (by norm_num : (2 : ℝ) ≤ 199 / 50) (show (2 : ℝ) ≤ Real.log D / Real.log (z : ℝ) by linarith only [hs₀_ge_v]) hs₀_ge_v
    exact (mul_le_mul_of_nonneg_left (by linarith only [h_m]) h_Vz_pos.le).trans h1
  have h_p_bound : ∀ p ∈ S,
      (1 - Real.log (p : ℝ) / Real.log y) * (riMainUpper (D / (p : ℝ)) z / (p : ℝ)) ≤
        mertensProd z *
          ((riM / (199 / 50 : ℝ)) * (p3Integrand (Real.log (p : ℝ) / Real.log D) * (1 / (p : ℝ))) +
            (1 / 100 : ℝ) * (1 / (p : ℝ))) := by
    intro p hp
    have hp_mem := Finset.mem_sdiff.mp hp
    have hp_lt : p < Nat.floor y + 1 := (Nat.mem_primesBelow.mp hp_mem.1).1
    have hp_pr := (Nat.mem_primesBelow.mp hp_mem.1).2
    have hp_ge_z : z ≤ p := by
      by_contra hlt; exact hp_mem.2 (Nat.mem_primesBelow.mpr ⟨lt_of_not_ge hlt, hp_pr⟩)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
    have hp_le_y : (p : ℝ) ≤ y :=
      (by exact_mod_cast Nat.lt_succ_iff.mp hp_lt : (p : ℝ) ≤ (Nat.floor y : ℝ)).trans
        (Nat.floor_le (by positivity))
    have h_wt_nn : 0 ≤ 1 - Real.log (p : ℝ) / Real.log y := by
      have h1 : Real.log (p : ℝ) ≤ Real.log y := Real.log_le_log hp_pos hp_le_y
      have h2 : Real.log (p : ℝ) / Real.log y ≤ 1 := (div_le_one hlogy_pos).mpr h1
      linarith only [h2]
    have h_wt_le1 : 1 - Real.log (p : ℝ) / Real.log y ≤ 1 := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.one_lt.le
      have h1 : 0 ≤ Real.log (p : ℝ) / Real.log y := div_nonneg (Real.log_nonneg hp1) hlogy_pos.le
      linarith only [h1]
    have hz_le_Dp : (z : ℝ) ≤ D / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      calc (z : ℝ) * (p : ℝ) ≤ D ^ (50 / 199 : ℝ) * D ^ (50 / 67 : ℝ) :=
            mul_le_mul hz_ub hp_le_y hp_pos.le (by positivity)
        _ = D ^ ((50 / 199 : ℝ) + 50 / 67) := (Real.rpow_add hD_pos _ _).symm
        _ ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD_gt1.le (by norm_num)
        _ = D := Real.rpow_one D
    have h_up := (h_bar z hz_Z₀ (D / (p : ℝ))).1 hz_le_Dp
    have h_sp_le3 : Real.log (D / (p : ℝ)) / Real.log (z : ℝ) ≤ 3 := by
      have h_le_z : D / (p : ℝ) ≤ D / (z : ℝ) :=
        div_le_div_of_nonneg_left hD_pos.le hz_pos (by exact_mod_cast hp_ge_z)
      have h_Dp_pos : 0 < D / (p : ℝ) := div_pos hD_pos hp_pos
      have h_log_le : Real.log (D / (p : ℝ)) ≤ Real.log (D / (z : ℝ)) :=
        Real.log_le_log h_Dp_pos h_le_z
      have h_div_eq : Real.log (D / (z : ℝ)) / Real.log (z : ℝ) = Real.log D / Real.log (z : ℝ) - 1 := by
        rw [Real.log_div hD_pos.ne' hz_pos.ne', sub_div, div_self hlogz_pos.ne']
      calc Real.log (D / (p : ℝ)) / Real.log (z : ℝ)
          ≤ Real.log (D / (z : ℝ)) / Real.log (z : ℝ) := div_le_div_of_nonneg_right h_log_le hlogz_pos.le
        _ = Real.log D / Real.log (z : ℝ) - 1 := h_div_eq
        _ ≤ 3 := by linarith only [hs₀_le_399]
    have h_phi_eq : riPhiUpper (Real.log (D / (p : ℝ)) / Real.log (z : ℝ)) =
        riM / (Real.log (D / (p : ℝ)) / Real.log (z : ℝ)) := by
      unfold riPhiUpper; simp only [h_sp_le3, ↓reduceIte]
    have h_sp_lb : (199 / 50 : ℝ) * (1 - Real.log (p : ℝ) / Real.log D) ≤
        Real.log (D / (p : ℝ)) / Real.log (z : ℝ) := by
      have h_eq : Real.log (D / (p : ℝ)) / Real.log (z : ℝ) =
          (Real.log D / Real.log (z : ℝ)) * (1 - Real.log (p : ℝ) / Real.log D) := by
        rw [Real.log_div hD_pos.ne' hp_pos.ne']
        field_simp [hlogD_pos.ne', hlogz_pos.ne']
      have h_1t_nn : 0 ≤ 1 - Real.log (p : ℝ) / Real.log D := by
        have h1 : Real.log (p : ℝ) ≤ Real.log y := Real.log_le_log hp_pos hp_le_y
        have h2 : Real.log (p : ℝ) ≤ Real.log D := h1.trans (by rw [hlogy_eq]; linarith only [hlogD_pos])
        have h3 : Real.log (p : ℝ) / Real.log D ≤ 1 := (div_le_one hlogD_pos).mpr h2
        linarith only [h3]
      rw [h_eq]
      exact mul_le_mul_of_nonneg_right hs₀_ge_v h_1t_nn
    have h_1t_pos : 0 < 1 - Real.log (p : ℝ) / Real.log D := by
      have h1 : Real.log (p : ℝ) / Real.log D ≤ 50 / 67 := by
        rw [div_le_iff₀ hlogD_pos]
        calc Real.log (p : ℝ) ≤ Real.log y := Real.log_le_log hp_pos hp_le_y
          _ = (50 / 67 : ℝ) * Real.log D := hlogy_eq
      linarith only [h1]
    have h_M_pos : 0 < riM := by linarith only [riM_and_riDeltaL_bounds.1]
    have h_phi_ub : riPhiUpper (Real.log (D / (p : ℝ)) / Real.log (z : ℝ)) ≤
        (riM / (199 / 50 : ℝ)) / (1 - Real.log (p : ℝ) / Real.log D) := by
      rw [h_phi_eq, div_div]
      exact div_le_div_of_nonneg_left h_M_pos.le (by positivity) h_sp_lb
    have h_wt_eq : 1 - Real.log (p : ℝ) / Real.log y = 1 - (67 / 50 : ℝ) * (Real.log (p : ℝ) / Real.log D) := by
      rw [hlogy_eq]; field_simp [hlogD_pos.ne']
    have h_main_ub :
        (1 - Real.log (p : ℝ) / Real.log y) * (riMainUpper (D / (p : ℝ)) z / (p : ℝ)) ≤
          mertensProd z * ((1 - Real.log (p : ℝ) / Real.log y) *
            (riPhiUpper (Real.log (D / (p : ℝ)) / Real.log (z : ℝ)) + 1 / 100) * (1 / (p : ℝ))) := by
      have h1 := div_le_div_of_nonneg_right h_up hp_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 h_wt_nn
      calc (1 - Real.log (p : ℝ) / Real.log y) * (riMainUpper (D / (p : ℝ)) z / (p : ℝ))
          ≤ (1 - Real.log (p : ℝ) / Real.log y) *
              ((mertensProd z * (riPhiUpper (Real.log (D / (p : ℝ)) / Real.log (z : ℝ)) + 1 / 100)) / (p : ℝ)) := h2
        _ = mertensProd z * ((1 - Real.log (p : ℝ) / Real.log y) *
              (riPhiUpper (Real.log (D / (p : ℝ)) / Real.log (z : ℝ)) + 1 / 100) * (1 / (p : ℝ))) := by ring
    refine h_main_ub.trans (mul_le_mul_of_nonneg_left ?_ h_Vz_pos.le)
    have h_part1 : (1 - Real.log (p : ℝ) / Real.log y) *
        riPhiUpper (Real.log (D / (p : ℝ)) / Real.log (z : ℝ)) * (1 / (p : ℝ)) ≤
        (riM / (199 / 50 : ℝ)) * (p3Integrand (Real.log (p : ℝ) / Real.log D) * (1 / (p : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_left h_phi_ub h_wt_nn
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / (p : ℝ))
      calc (1 - Real.log (p : ℝ) / Real.log y) *
              riPhiUpper (Real.log (D / (p : ℝ)) / Real.log (z : ℝ)) * (1 / (p : ℝ))
          ≤ (1 - Real.log (p : ℝ) / Real.log y) *
              ((riM / (199 / 50 : ℝ)) / (1 - Real.log (p : ℝ) / Real.log D)) * (1 / (p : ℝ)) := h2
        _ = (riM / (199 / 50 : ℝ)) * (p3Integrand (Real.log (p : ℝ) / Real.log D) * (1 / (p : ℝ))) := by
            unfold p3Integrand; rw [h_wt_eq]; ring
    have h_part2 : (1 - Real.log (p : ℝ) / Real.log y) * (1 / 100 : ℝ) * (1 / (p : ℝ)) ≤
        (1 / 100 : ℝ) * (1 / (p : ℝ)) := by
      have h1 : (1 - Real.log (p : ℝ) / Real.log y) * (1 / 100 : ℝ) ≤ 1 / 100 := by
        linarith only [h_wt_le1]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith only [h_part1, h_part2]
  have h_sum_ub :
      ∑ p ∈ S, (1 - Real.log (p : ℝ) / Real.log y) * (riMainUpper (D / (p : ℝ)) z / (p : ℝ)) ≤
        mertensProd z *
          ((riM / (199 / 50 : ℝ)) *
            (((67 / 50 : ℝ) * Real.log ((199 / 50 : ℝ) / (67 / 50 : ℝ)) -
              ((67 / 50 : ℝ) - 1) * Real.log (((199 / 50 : ℝ) - 1) / ((67 / 50 : ℝ) - 1))) + 5 / 100) +
            (1 / 100 : ℝ) * 2) := by
    have h1 : ∑ p ∈ S, (1 - Real.log (p : ℝ) / Real.log y) * (riMainUpper (D / (p : ℝ)) z / (p : ℝ)) ≤
        mertensProd z *
          ((riM / (199 / 50 : ℝ)) *
            (∑ p ∈ S, p3Integrand (Real.log (p : ℝ) / Real.log D) * (1 / (p : ℝ))) +
            (1 / 100 : ℝ) * (∑ p ∈ S, (1 / (p : ℝ)))) := by
      calc ∑ p ∈ S, (1 - Real.log (p : ℝ) / Real.log y) * (riMainUpper (D / (p : ℝ)) z / (p : ℝ))
          ≤ ∑ p ∈ S, mertensProd z *
              ((riM / (199 / 50 : ℝ)) * (p3Integrand (Real.log (p : ℝ) / Real.log D) * (1 / (p : ℝ))) +
                (1 / 100 : ℝ) * (1 / (p : ℝ))) := Finset.sum_le_sum h_p_bound
        _ = mertensProd z *
              ((riM / (199 / 50 : ℝ)) *
                (∑ p ∈ S, p3Integrand (Real.log (p : ℝ) / Real.log D) * (1 / (p : ℝ))) +
                (1 / 100 : ℝ) * (∑ p ∈ S, (1 / (p : ℝ)))) := by
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h_sh := riemann_p3_shell_bound hC_pos hC hD_gt1 hD_log hz_ge2000
    have h_inv := p3_prime_inv_sum_le_two hC_pos hC hD_gt1 hD_log hz_ge2000
    have h_M_nn : 0 ≤ riM / (199 / 50 : ℝ) := by linarith only [riM_and_riDeltaL_bounds.1]
    have h2 := mul_le_mul_of_nonneg_left h_sh h_M_nn
    have h3 : (1 / 100 : ℝ) * (∑ p ∈ S, (1 / (p : ℝ))) ≤ (1 / 100 : ℝ) * 2 := by linarith only [h_inv]
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith only [h2, h3]) h_Vz_pos.le)
  have h_phi_v_lb :
      (riM / (199 / 50 : ℝ)) * (Real.log ((199 / 50 : ℝ) - 1) - 13 / 1000) ≤
        riPhiLower (199 / 50 : ℝ) := by
    have h_eq : riPhiLower (199 / 50 : ℝ) =
        (riM * Real.log ((199 / 50 : ℝ) - 1) - riDeltaL) / (199 / 50 : ℝ) := by
      unfold riPhiLower; norm_num
    obtain ⟨hM_lo, _, _, _, hdL_div, _⟩ := riM_and_riDeltaL_bounds
    have h_M_pos : 0 < riM := by linarith only [hM_lo]
    have h_dL : riDeltaL ≤ (13 / 1000 : ℝ) * riM := (div_le_iff₀ h_M_pos).mp hdL_div
    rw [h_eq]
    have h1 : riM * (Real.log ((199 / 50 : ℝ) - 1) - 13 / 1000) ≤
        riM * Real.log ((199 / 50 : ℝ) - 1) - riDeltaL := by linarith only [h_dL]
    calc (riM / (199 / 50 : ℝ)) * (Real.log ((199 / 50 : ℝ) - 1) - 13 / 1000)
        = (riM * (Real.log ((199 / 50 : ℝ) - 1) - 13 / 1000)) / (199 / 50 : ℝ) := by ring
      _ ≤ (riM * Real.log ((199 / 50 : ℝ) - 1) - riDeltaL) / (199 / 50 : ℝ) :=
          div_le_div_of_nonneg_right h1 (by norm_num)
  have h_bracket := richert_integral_exact_and_brackets.2.1
  obtain ⟨hM_lo, _, _, _, _, _⟩ := riM_and_riDeltaL_bounds
  have h_coeff :
      (1 / 4 : ℝ) ≤
        ((riM / (199 / 50 : ℝ)) * (Real.log ((199 / 50 : ℝ) - 1) - 13 / 1000) - 1 / 100) -
          (5000 / 6523 : ℝ) *
            ((riM / (199 / 50 : ℝ)) *
              (((67 / 50 : ℝ) * Real.log ((199 / 50 : ℝ) / (67 / 50 : ℝ)) -
                ((67 / 50 : ℝ) - 1) * Real.log (((199 / 50 : ℝ) - 1) / ((67 / 50 : ℝ) - 1))) + 5 / 100) +
              (1 / 100 : ℝ) * 2) := by
    have h_M_nn : 0 ≤ riM / (199 / 50 : ℝ) := by linarith only [hM_lo]
    have h_br_mul := mul_le_mul_of_nonneg_left h_bracket h_M_nn
    have h_Mv : (89 / 100 : ℝ) ≤ riM / (199 / 50 : ℝ) := by linarith only [hM_lo]
    linarith only [h_br_mul, h_Mv]
  have h_final_coeff :
      (1 / 4 : ℝ) * mertensProd z ≤
        mertensProd z * (riPhiLower (199 / 50 : ℝ) - 1 / 100) -
          (5000 / 6523 : ℝ) *
            (mertensProd z *
              ((riM / (199 / 50 : ℝ)) *
                (((67 / 50 : ℝ) * Real.log ((199 / 50 : ℝ) / (67 / 50 : ℝ)) -
                  ((67 / 50 : ℝ) - 1) * Real.log (((199 / 50 : ℝ) - 1) / ((67 / 50 : ℝ) - 1))) + 5 / 100) +
                (1 / 100 : ℝ) * 2)) := by
    have h1 := mul_le_mul_of_nonneg_left h_coeff h_Vz_pos.le
    have h2 := mul_le_mul_of_nonneg_left h_phi_v_lb h_Vz_pos.le
    linarith only [h1, h2]
  linarith only [h_final_coeff, h_low_bar, h_sum_ub]

/-- **A2_03.1 (Unconditional `P₃` in Every Sufficiently Large Square-Root Interval `(X, X + ⌊2√X⌋₊ + 1]`)**:
For all sufficiently large `X : ℕ`, there exists `m ∈ Finset.Ioc X (X + ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1)`
with `m.primeFactorsList.length ≤ 3`. -/
theorem eventually_exists_P3_in_sqrt_interval :
    ∀ᶠ X : ℕ in Filter.atTop,
      ∃ m ∈ Finset.Ioc X (X + ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1),
        m.primeFactorsList.length ≤ 3 := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_sum_prime_inv_sdiff_sub_log_log_le
  obtain ⟨Z₀, hZ₀2, h_bar⟩ := riMain_asymptotic_barrier_bounds (ε := (1 / 100 : ℝ)) (by norm_num)
  let c_M : ℝ := (1 / 2 : ℝ) * Real.exp (-Real.eulerMascheroniConstant)
  have hc_M_pos : 0 < c_M := by dsimp [c_M]; positivity
  have h_mert_ev : ∀ᶠ N : ℕ in Filter.atTop,
      c_M ≤ Real.log (N : ℝ) * ∏ p ∈ N.primesBelow, (1 - 1 / (p : ℝ)) := by
    have h_tend := tendsto_log_mul_prod_one_sub_inv_prime
    have h_lt : c_M < Real.exp (-Real.eulerMascheroniConstant) := by
      dsimp [c_M]; linarith only [Real.exp_pos (-Real.eulerMascheroniConstant)]
    exact h_tend (Ici_mem_nhds h_lt)
  obtain ⟨N_m, hNm⟩ := Filter.eventually_atTop.mp h_mert_ev
  let M_z : ℕ := max 2000 (max Z₀ N_m)
  let L₀ : ℝ := max 1000 (max (3 * max 300 (1000 * 200 * (16 + 4 * C)))
    (max (8 * Real.log ((M_z + 1 : ℕ) : ℝ)) 1))
  let X₀ : ℕ := max 1000000 (max (Nat.ceil (Real.exp L₀))
    (max (Nat.ceil ((16001 / c_M) ^ (2000 : ℕ))) (Nat.ceil ((13 : ℝ) ^ (10 : ℕ)))))
  rw [Filter.eventually_atTop]
  refine ⟨X₀, fun X hX ↦ ?_⟩
  have hX_ge_1M : 1000000 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_L₀ : L₀ ≤ Real.log (X : ℝ) := by
    have h1 : Nat.ceil (Real.exp L₀) ≤ X :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hX)
    have h2 : Real.exp L₀ ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast h1)
    exact (by rw [Real.log_exp] : L₀ ≤ Real.log (Real.exp L₀)).trans
      (Real.log_le_log (Real.exp_pos _) h2)
  have hlogX_1000 : 1000 ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hlogX_L₀
  let D : ℝ := (X : ℝ) ^ (499 / 1000 : ℝ)
  have hD_gt1 : 1 < D := Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < X)) (by norm_num)
  have hD_pos : 0 < D := by linarith only [hD_gt1]
  have hlogD_eq : Real.log D = (499 / 1000 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hX_pos _
  have hD_log : max 300 (1000 * 200 * (16 + 4 * C)) ≤ Real.log D := by
    have h1 : 3 * max 300 (1000 * 200 * (16 + 4 * C)) ≤ Real.log (X : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlogX_L₀
    have hmax_pos : 0 ≤ max (300 : ℝ) (1000 * 200 * (16 + 4 * C)) :=
      le_trans (by norm_num) (le_max_left _ _)
    calc max (300 : ℝ) (1000 * 200 * (16 + 4 * C))
        ≤ (499 / 1000 : ℝ) * (3 * max (300 : ℝ) (1000 * 200 * (16 + 4 * C))) := by
            rw [← mul_assoc]
            exact le_mul_of_one_le_left hmax_pos (by norm_num)
      _ ≤ (499 / 1000 : ℝ) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = Real.log D := hlogD_eq.symm
  let z : ℕ := ⌊D ^ (50 / 199 : ℝ)⌋₊
  let y : ℝ := D ^ (50 / 67 : ℝ)
  let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
  let A : Finset ℕ := Finset.Ioc X (X + H)
  have hz_ge_Mz : M_z ≤ z := by
    have h1 : 8 * Real.log ((M_z + 1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlogX_L₀
    have hM1_pos : (0 : ℝ) < ((M_z + 1 : ℕ) : ℝ) := by positivity
    have h_pow : ((M_z + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by
      have h2 : Real.log ((M_z + 1 : ℕ) : ℝ) ≤ Real.log ((X : ℝ) ^ (1 / 8 : ℝ)) := by
        rw [Real.log_rpow hX_pos]; linarith only [h1]
      exact (Real.log_le_log_iff hM1_pos (by positivity)).mp h2
    have h_rpow_eq : D ^ (50 / 199 : ℝ) = (X : ℝ) ^ (499 / 3980 : ℝ) := by
      dsimp [D]; rw [← Real.rpow_mul hX_pos.le]; norm_num
    have h_exp : (X : ℝ) ^ (1 / 8 : ℝ) ≤ D ^ (50 / 199 : ℝ) := by
      rw [h_rpow_eq]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
    have h_lt : (M_z : ℝ) < D ^ (50 / 199 : ℝ) := by
      have h_cast : (M_z : ℝ) + 1 = ((M_z + 1 : ℕ) : ℝ) := by push_cast; ring
      linarith only [h_pow, h_exp, h_cast]
    have h_nat : M_z ≤ z := Nat.le_floor (by linarith only [h_lt])
    exact h_nat
  have hz_ge2000_nat : 2000 ≤ z := (le_max_left _ _).trans hz_ge_Mz
  have hz_ge2000 : (2000 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge2000_nat
  have hz_Z₀ : Z₀ ≤ z := ((le_max_left _ _).trans (le_max_right _ _)).trans hz_ge_Mz
  have hz_Nm : N_m ≤ z := ((le_max_right _ _).trans (le_max_right _ _)).trans hz_ge_Mz
  have hz_ge2 : 2 ≤ z := by omega
  have hy_gt1 : 1 < y := Real.one_lt_rpow hD_gt1 (by norm_num)
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy_gt1
  have hlogy_eq : Real.log y = (499 / 1340 : ℝ) * Real.log (X : ℝ) := by
    dsimp [y, D]; rw [← Real.rpow_mul hX_pos.le, Real.log_rpow hX_pos]; norm_num
  have h_log_bound : ∀ m ∈ A, Real.log (m : ℝ) < (((3 + 1 : ℕ) : ℝ) - (6523 / 5000 : ℝ)) * Real.log y := by
    intro m hm
    have hm_ioc := Finset.mem_Ioc.mp hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hH_le_X : H ≤ X := by
      have hsqrt_le : 2 * Real.sqrt (X : ℝ) ≤ (X : ℝ) - 1 := by
        have h1 : (1000 : ℝ) ≤ Real.sqrt (X : ℝ) := by
          rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast hX_ge_1M
        nlinarith only [h1, Real.sq_sqrt hX_pos.le]
      have hfl : (⌊2 * Real.sqrt (X : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := Nat.floor_le (by positivity)
      have hH_r : (H : ℝ) ≤ (X : ℝ) := by dsimp [H]; push_cast; linarith only [hfl, hsqrt_le]
      exact_mod_cast hH_r
    have hm_le_2X : (m : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (hm_ioc.2.trans (by omega : X + H ≤ 2 * X))
    have hlogm_le : Real.log (m : ℝ) ≤ Real.log 2 + Real.log (X : ℝ) := by
      calc Real.log (m : ℝ) ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log hm_pos hm_le_2X
        _ = Real.log 2 + Real.log (X : ℝ) := Real.log_mul (by norm_num) hX_pos.ne'
    have h_diff_pos : Real.log 2 < ((((3 + 1 : ℕ) : ℝ) - (6523 / 5000 : ℝ)) * (499 / 1340 : ℝ) - 1) * Real.log (X : ℝ) := by
      have hlog2 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
      nlinarith only [hlog2, hlogX_1000]
    rw [hlogy_eq]
    linarith only [hlogm_le, h_diff_pos]
  have hA_ge1 : ∀ m ∈ A, 1 ≤ m := fun m hm ↦ by have := (Finset.mem_Ioc.mp hm).1; omega
  have h_sift_main :=
    (exists_mem_primeFactorsList_length_le_of_richert_sum A hA_ge1 (r := 3) hz_ge2
      (by norm_num : (0 : ℝ) < 6523 / 5000) hy_gt1 h_log_bound).2
  apply h_sift_main
  -- Lower bound |A_z| - (1/Λ) ∑_{p ∈ S} (1 - log p / log y) |(A_p)_z|
  set S := (Nat.floor y + 1).primesBelow \ z.primesBelow
  have h_z_le_D : (z : ℝ) ≤ D := (Nat.floor_le (by positivity) : (z : ℝ) ≤ D ^ (50 / 199 : ℝ)).trans
    ((Real.rpow_le_rpow_of_exponent_le hD_gt1.le (by norm_num)).trans_eq (Real.rpow_one D))
  have h_low_sift := siftedCount_Ioc_lower X H hD_gt1.le h_z_le_D
  have h_up_sift : ∀ p ∈ S,
      (((A.filter (p ∣ ·)).filter (fun m ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ m)).card : ℝ) ≤
        ((H : ℝ) / (p : ℝ)) * riMainUpper (D / (p : ℝ)) z + D / (p : ℝ) := by
    intro p hp
    have hp_mem := Finset.mem_sdiff.mp hp
    have hp_lt : p < Nat.floor y + 1 := (Nat.mem_primesBelow.mp hp_mem.1).1
    have hp_pr := (Nat.mem_primesBelow.mp hp_mem.1).2
    have hp_ge_z : z ≤ p := by
      by_contra hlt; exact hp_mem.2 (Nat.mem_primesBelow.mpr ⟨lt_of_not_ge hlt, hp_pr⟩)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
    have hp_le_y : (p : ℝ) ≤ y :=
      (by exact_mod_cast Nat.lt_succ_iff.mp hp_lt : (p : ℝ) ≤ (Nat.floor y : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hz_le_Dp : (z : ℝ) ≤ D / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      calc (z : ℝ) * (p : ℝ) ≤ D ^ (50 / 199 : ℝ) * D ^ (50 / 67 : ℝ) :=
            mul_le_mul (Nat.floor_le (by positivity)) hp_le_y hp_pos.le (by positivity)
        _ = D ^ ((50 / 199 : ℝ) + 50 / 67) := (Real.rpow_add hD_pos _ _).symm
        _ ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD_gt1.le (by norm_num)
        _ = D := Real.rpow_one D
    have h1_le_Dp : 1 ≤ D / (p : ℝ) := hz_ge2000.trans hz_le_Dp |>.trans' (by norm_num)
    exact siftedCount_Ioc_dvd_prime_upper X H hp_pr hp_ge_z h1_le_Dp hz_le_Dp
  have h_wt_nn : ∀ p ∈ S, 0 ≤ 1 - Real.log (p : ℝ) / Real.log y := by
    intro p hp
    have hp_mem := Finset.mem_sdiff.mp hp
    have hp_lt : p < Nat.floor y + 1 := (Nat.mem_primesBelow.mp hp_mem.1).1
    have hp_pr := (Nat.mem_primesBelow.mp hp_mem.1).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
    have hp_le_y : (p : ℝ) ≤ y :=
      (by exact_mod_cast Nat.lt_succ_iff.mp hp_lt : (p : ℝ) ≤ (Nat.floor y : ℝ)).trans
        (Nat.floor_le (by positivity))
    have h1 : Real.log (p : ℝ) / Real.log y ≤ 1 := (div_le_one hlogy_pos).mpr (Real.log_le_log hp_pos hp_le_y)
    linarith only [h1]
  have h_wt_le1 : ∀ p ∈ S, 1 - Real.log (p : ℝ) / Real.log y ≤ 1 := by
    intro p hp
    have hp_pr := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.one_lt.le
    have h1 : 0 ≤ Real.log (p : ℝ) / Real.log y := div_nonneg (Real.log_nonneg hp1) hlogy_pos.le
    linarith only [h1]
  have h_rich_sum_lb :
      (H : ℝ) * (riMainLower D z - (5000 / 6523 : ℝ) * ∑ p ∈ S,
          (1 - Real.log (p : ℝ) / Real.log y) * (riMainUpper (D / (p : ℝ)) z / (p : ℝ))) -
        3 * D ≤
      ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)).card : ℝ) -
        (1 / (6523 / 5000 : ℝ)) * ∑ p ∈ S, (1 - Real.log (p : ℝ) / Real.log y) *
          (((A.filter (p ∣ ·)).filter (fun m ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ m)).card : ℝ) := by
    have h_sum_le :
        ∑ p ∈ S, (1 - Real.log (p : ℝ) / Real.log y) *
            (((A.filter (p ∣ ·)).filter (fun m ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ m)).card : ℝ) ≤
          (H : ℝ) * ∑ p ∈ S, (1 - Real.log (p : ℝ) / Real.log y) * (riMainUpper (D / (p : ℝ)) z / (p : ℝ)) +
            D * ∑ p ∈ S, (1 / (p : ℝ)) := by
      have h1 : ∑ p ∈ S, (1 - Real.log (p : ℝ) / Real.log y) *
            (((A.filter (p ∣ ·)).filter (fun m ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ m)).card : ℝ) ≤
          ∑ p ∈ S, ((H : ℝ) * ((1 - Real.log (p : ℝ) / Real.log y) * (riMainUpper (D / (p : ℝ)) z / (p : ℝ))) +
            D * (1 / (p : ℝ))) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have h_mul := mul_le_mul_of_nonneg_left (h_up_sift p hp) (h_wt_nn p hp)
        have h_err : (1 - Real.log (p : ℝ) / Real.log y) * (D / (p : ℝ)) ≤ D * (1 / (p : ℝ)) := by
          have hp_pos : (0 : ℝ) < (p : ℝ) := by
            exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2.pos
          calc (1 - Real.log (p : ℝ) / Real.log y) * (D / (p : ℝ))
              ≤ 1 * (D / (p : ℝ)) := mul_le_mul_of_nonneg_right (h_wt_le1 p hp) (div_nonneg hD_pos.le hp_pos.le)
            _ = D * (1 / (p : ℝ)) := by ring
        calc (1 - Real.log (p : ℝ) / Real.log y) *
              (((A.filter (p ∣ ·)).filter (fun m ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ m)).card : ℝ)
            ≤ (1 - Real.log (p : ℝ) / Real.log y) *
                (((H : ℝ) / (p : ℝ)) * riMainUpper (D / (p : ℝ)) z + D / (p : ℝ)) := h_mul
          _ = (H : ℝ) * ((1 - Real.log (p : ℝ) / Real.log y) * (riMainUpper (D / (p : ℝ)) z / (p : ℝ))) +
                (1 - Real.log (p : ℝ) / Real.log y) * (D / (p : ℝ)) := by ring
          _ ≤ (H : ℝ) * ((1 - Real.log (p : ℝ) / Real.log y) * (riMainUpper (D / (p : ℝ)) z / (p : ℝ))) +
                D * (1 / (p : ℝ)) := by linarith only [h_err]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
      exact h1
    have h_inv2 := p3_prime_inv_sum_le_two hC_pos hC hD_gt1 hD_log hz_ge2000
    have h_rem_le : D + (5000 / 6523 : ℝ) * (D * ∑ p ∈ S, (1 / (p : ℝ))) ≤ 3 * D := by
      have h1 : D * ∑ p ∈ S, (1 / (p : ℝ)) ≤ 2 * D := by nlinarith only [h_inv2, hD_pos]
      linarith only [h1, hD_pos]
    have h_inv_lam : (1 / (6523 / 5000 : ℝ)) = 5000 / 6523 := by norm_num
    rw [h_inv_lam]
    linarith only [h_low_sift, h_sum_le, h_rem_le]
  have h_mt := p3_main_term_lower hC_pos hC h_bar hD_gt1 hD_log hz_ge2000 hz_Z₀
  have h_bad_le : ((A.filter (fun m ↦ ∃ p ∈ S, p ^ 2 ∣ m)).card : ℝ) ≤ D := by
    have h1 := card_Ioc_exists_prime_sq_dvd_le X H hz_ge2 (y_nat := Nat.floor y)
    have hH_ub : (H : ℝ) ≤ 3 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      have hfl : (⌊2 * Real.sqrt (X : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := Nat.floor_le (by positivity)
      have hsq : Real.sqrt (X : ℝ) = (X : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (X : ℝ)
      have hX1 : 1 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
      dsimp [H]; push_cast; linarith only [hfl, hsq, hX1]
    have hz_lb_8 : (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) ≤ (z : ℝ) := by
      have h_rpow_eq : D ^ (50 / 199 : ℝ) = (X : ℝ) ^ (499 / 3980 : ℝ) := by
        dsimp [D]; rw [← Real.rpow_mul hX_pos.le]; norm_num
      have h_exp : (X : ℝ) ^ (1 / 8 : ℝ) ≤ D ^ (50 / 199 : ℝ) := by
        rw [h_rpow_eq]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
      have h_lt : D ^ (50 / 199 : ℝ) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith only [h_exp, h_lt, hz_ge2000]
    have h_2Hz : 2 * (H : ℝ) / (z : ℝ) ≤ 12 * (X : ℝ) ^ (3 / 8 : ℝ) := by
      have h_num : 2 * (H : ℝ) ≤ 6 * (X : ℝ) ^ (1 / 2 : ℝ) := by linarith only [hH_ub]
      have h_rpow : (X : ℝ) ^ (1 / 2 : ℝ) / (X : ℝ) ^ (1 / 8 : ℝ) = (X : ℝ) ^ (3 / 8 : ℝ) := by
        rw [← Real.rpow_sub hX_pos]; norm_num
      calc 2 * (H : ℝ) / (z : ℝ) ≤ (6 * (X : ℝ) ^ (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ)) :=
            div_le_div₀ (by positivity) h_num (by positivity) hz_lb_8
        _ = 12 * ((X : ℝ) ^ (1 / 2 : ℝ) / (X : ℝ) ^ (1 / 8 : ℝ)) := by ring
        _ = 12 * (X : ℝ) ^ (3 / 8 : ℝ) := by rw [h_rpow]
    have hy_le : (Nat.floor y : ℝ) ≤ (X : ℝ) ^ (3 / 8 : ℝ) := by
      have hfl : (Nat.floor y : ℝ) ≤ y := Nat.floor_le (by positivity)
      have hy_eq : y = (X : ℝ) ^ (499 / 1340 : ℝ) := by
        dsimp [y, D]; rw [← Real.rpow_mul hX_pos.le]; norm_num
      have h_exp : (X : ℝ) ^ (499 / 1340 : ℝ) ≤ (X : ℝ) ^ (3 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
      linarith only [hfl, hy_eq, h_exp]
    have h13_le : 13 * (X : ℝ) ^ (3 / 8 : ℝ) ≤ D := by
      have h1 : Nat.ceil ((13 : ℝ) ^ (10 : ℕ)) ≤ X :=
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
      have h2 : (13 : ℝ) ^ (10 : ℕ) ≤ (X : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have h3 : (13 : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by
        calc (13 : ℝ) = ((13 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (X : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
      have h4 : (X : ℝ) ^ (3 / 8 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) ≤ D := by
        rw [← Real.rpow_add hX_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
      calc 13 * (X : ℝ) ^ (3 / 8 : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ ≤ D := by linarith only [h4]
    linarith only [h1, h_2Hz, hy_le, h13_le]
  have h_gap : 4 * D < (H : ℝ) * ((1 / 4 : ℝ) * mertensProd z) := by
    have h_mert_z := hNm z hz_Nm
    change c_M ≤ Real.log (z : ℝ) * mertensProd z at h_mert_z
    have h_logz_le_X : Real.log (z : ℝ) ≤ Real.log (X : ℝ) := by
      have hz_le_X : (z : ℝ) ≤ (X : ℝ) := h_z_le_D.trans
        ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)).trans_eq
          (Real.rpow_one _))
      exact Real.log_le_log (by linarith only [hz_ge2000]) hz_le_X
    have h_logX_ub : Real.log (X : ℝ) ≤ 2000 * (X : ℝ) ^ (1 / 2000 : ℝ) := by
      have h1 := Real.log_le_rpow_div hX_pos.le (by norm_num : (0 : ℝ) < 1 / 2000)
      linarith only [h1]
    have hH_lb : 2 * (X : ℝ) ^ (1 / 2 : ℝ) < (H : ℝ) := by
      have hfl := Nat.lt_floor_add_one (2 * Real.sqrt (X : ℝ))
      have hsq : Real.sqrt (X : ℝ) = (X : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (X : ℝ)
      dsimp [H]; push_cast; linarith only [hfl, hsq]
    have h_mert_lb : c_M / (2000 * (X : ℝ) ^ (1 / 2000 : ℝ)) ≤ mertensProd z := by
      have h1 : c_M ≤ (2000 * (X : ℝ) ^ (1 / 2000 : ℝ)) * mertensProd z := by
        have h_pos_m : 0 ≤ mertensProd z := (mertensProd_pos_buchstab_and_ri_sandwich.1 z).le
        have h_log_le : Real.log (z : ℝ) ≤ 2000 * (X : ℝ) ^ (1 / 2000 : ℝ) := h_logz_le_X.trans h_logX_ub
        exact h_mert_z.trans (mul_le_mul_of_nonneg_right h_log_le h_pos_m)
      exact (div_le_iff₀ (by positivity)).mpr (by linarith only [h1])
    have h_X_big : 16001 / c_M ≤ (X : ℝ) ^ (1 / 2000 : ℝ) := by
      have h1 : Nat.ceil ((16001 / c_M) ^ (2000 : ℕ)) ≤ X :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
      have h2 : (16001 / c_M) ^ (2000 : ℕ) ≤ (X : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
      calc 16001 / c_M = ((16001 / c_M) ^ (2000 : ℕ)) ^ (1 / 2000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (X : ℝ) ^ (1 / 2000 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have h_4D_lt : 4 * D < (c_M / 4000) * (X : ℝ) ^ (999 / 2000 : ℝ) := by
      have h_pow : (X : ℝ) ^ (999 / 2000 : ℝ) = D * (X : ℝ) ^ (1 / 2000 : ℝ) := by
        dsimp [D]; rw [← Real.rpow_add hX_pos]; norm_num
      rw [h_pow]
      have h1 : (4000 * 4 : ℝ) < c_M * (X : ℝ) ^ (1 / 2000 : ℝ) := by
        have h_mul := (div_le_iff₀ hc_M_pos).mp h_X_big
        linarith only [h_mul]
      nlinarith only [h1, hD_pos]
    have h_rhs_lb : (c_M / 4000) * (X : ℝ) ^ (999 / 2000 : ℝ) ≤ (H : ℝ) * ((1 / 4 : ℝ) * mertensProd z) := by
      have h_rpow : (X : ℝ) ^ (1 / 2 : ℝ) / (X : ℝ) ^ (1 / 2000 : ℝ) = (X : ℝ) ^ (999 / 2000 : ℝ) := by
        rw [← Real.rpow_sub hX_pos]; norm_num
      calc (c_M / 4000) * (X : ℝ) ^ (999 / 2000 : ℝ)
          = (2 * (X : ℝ) ^ (1 / 2 : ℝ)) * ((1 / 4 : ℝ) * (c_M / (2000 * (X : ℝ) ^ (1 / 2000 : ℝ)))) := by
            rw [← h_rpow]; ring
        _ ≤ (H : ℝ) * ((1 / 4 : ℝ) * mertensProd z) :=
            mul_le_mul hH_lb.le (mul_le_mul_of_nonneg_left h_mert_lb (by norm_num)) (by positivity) (by positivity)
    linarith only [h_4D_lt, h_rhs_lb]
  have h_H_mt : (H : ℝ) * ((1 / 4 : ℝ) * mertensProd z) ≤
      (H : ℝ) * (riMainLower D z - (5000 / 6523 : ℝ) * ∑ p ∈ S,
        (1 - Real.log (p : ℝ) / Real.log y) * (riMainUpper (D / (p : ℝ)) z / (p : ℝ))) :=
    mul_le_mul_of_nonneg_left h_mt (Nat.cast_nonneg H)
  linarith only [h_bad_le, h_gap, h_H_mt, h_rich_sum_lb]

/-- **A2_03.2 (Unconditional `P₃` in Every Sufficiently Large Andrica Window)**:
For all sufficiently large `n : ℕ`, the Andrica window `counterexampleInterval n` contains an
almost-prime `P₃` (`m.primeFactorsList.length ≤ 3`) — unconditional, zero exceptional set. -/
theorem eventually_exists_P3_in_counterexampleInterval :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ m ∈ counterexampleInterval n, m.primeFactorsList.length ≤ 3 := by
  have h_tend : Filter.Tendsto nthPrime Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ Nat.le_trans (Nat.le_add_right n 2) (Nat.add_two_le_nth_prime n))
      Filter.tendsto_id
  refine (h_tend.eventually eventually_exists_P3_in_sqrt_interval).mono fun n hn ↦ ?_
  rw [counterexampleInterval, counterexampleUpper_eq]
  simpa only [show nthPrime n + 1 + ⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ =
    nthPrime n + ⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ + 1 by omega] using hn

end Andrica




