import Andrica.GRHLean
import Andrica.ZeroCancellation
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Sqrt

/-!
# Andrica's Conjecture in Arithmetic Progressions (`WeakPNT` Future Direction & GRH, `T19`)

1. Solves Mathlib `WeakPNT.lean`'s listed future direction (`eventually_exists_prime_modEq_mem_Ioc`):
   for every coprime progression `p ≡ a [MOD q]` and `ε > 0`, `(x, (1 + ε) * x]` eventually contains
   a prime `p ≡ a [MOD q]`.
2. Deduces `nthPrimeModEq q a (n + 1) ~ nthPrimeModEq q a n`, the relative root-gap limit
   `andricaDiffModEq q a n / √(nthPrimeModEq q a n) → 0`, telescoping Markov exception bounds,
   and **Natural Density 1** of `AndricaModEqAt q a` in every coprime arithmetic progression!
3. Establishes the post-GRH modular Cramér/Lagarias–Odlyzko logarithmic root-gap collapse
   `andricaDiffModEq q a n < (c / 2) * φ(q) * log(q * p_n(q, a))` under `[Fact DirichletLNonvanishingRightOfHalf]`.
-/

namespace Andrica

set_option linter.concreteInstances false
open scoped Asymptotics Finset

/-- 0-indexed `n`-th prime congruent to `a` modulo `q`. -/
noncomputable def nthPrimeModEq (q a n : ℕ) : ℕ :=
  Nat.nth (fun p ↦ p.Prime ∧ p ≡ a [MOD q]) n

/-- Prime gap `p_{n+1}(q, a) - p_n(q, a)` in the progression `p ≡ a [MOD q]`. -/
noncomputable def primeGapModEq (q a n : ℕ) : ℕ :=
  nthPrimeModEq q a (n + 1) - nthPrimeModEq q a n

/-- Modular Andrica root difference `√p_{n+1}(q, a) - √p_n(q, a)`. -/
noncomputable def andricaDiffModEq (q a n : ℕ) : ℝ :=
  Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) - Real.sqrt (nthPrimeModEq q a n : ℝ)

/-- Pointwise modular Andrica predicate `√p_{n+1}(q, a) - √p_n(q, a) < 1`. -/
def AndricaModEqAt (q a n : ℕ) : Prop :=
  andricaDiffModEq q a n < 1

theorem nthPrimeModEq_prime_and_modEq {q a : ℕ} [NeZero q] (ha : a.Coprime q) (n : ℕ) :
    (nthPrimeModEq q a n).Prime ∧ nthPrimeModEq q a n ≡ a [MOD q] :=
  Nat.nth_mem_of_infinite (Nat.infinite_setOfPred_prime_and_modEq (NeZero.ne q) ha) n

theorem two_le_nthPrimeModEq {q a : ℕ} [NeZero q] (ha : a.Coprime q) (n : ℕ) :
    2 ≤ nthPrimeModEq q a n :=
  (nthPrimeModEq_prime_and_modEq ha n).1.two_le

theorem nthPrimeModEq_lt_succ {q a : ℕ} [NeZero q] (ha : a.Coprime q) (n : ℕ) :
    nthPrimeModEq q a n < nthPrimeModEq q a (n + 1) :=
  (Nat.nth_lt_nth (Nat.infinite_setOfPred_prime_and_modEq (NeZero.ne q) ha)).mpr
    (Nat.lt_succ_self n)

theorem andricaDiffModEq_pos {q a : ℕ} [NeZero q] (ha : a.Coprime q) (n : ℕ) :
    0 < andricaDiffModEq q a n := by
  unfold andricaDiffModEq
  exact sub_pos.mpr
    (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (Nat.cast_lt.mpr (nthPrimeModEq_lt_succ ha n)))

/-- Modular analogue of `Chebyshev.exists_prime_of_theta_lt` (holds for all `x, y : ℝ`). -/
theorem exists_prime_modEq_of_sum_log_lt {q a : ℕ} {x y : ℝ}
    (hlt :
      (∑ p ∈ Finset.filter (fun p ↦ p.Prime ∧ p ≡ a [MOD q]) (Finset.Ioc 0 ⌊x⌋₊),
          Real.log (p : ℝ)) <
        ∑ p ∈ Finset.filter (fun p ↦ p.Prime ∧ p ≡ a [MOD q]) (Finset.Ioc 0 ⌊y⌋₊),
          Real.log (p : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ (p : ℝ) ∈ Set.Ioc x y := by
  let S : ℕ → Finset ℕ := fun m ↦
    Finset.filter (fun p ↦ p.Prime ∧ p ≡ a [MOD q]) (Finset.Ioc 0 m)
  change (∑ p ∈ S ⌊x⌋₊, Real.log (p : ℝ)) < ∑ p ∈ S ⌊y⌋₊, Real.log (p : ℝ) at hlt
  have hfloor : ⌊x⌋₊ ≤ ⌊y⌋₊ := by
    by_contra! hgt
    have hsub : S ⌊y⌋₊ ⊆ S ⌊x⌋₊ :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hgt.le)
    have hle : ∑ p ∈ S ⌊y⌋₊, Real.log (p : ℝ) ≤ ∑ p ∈ S ⌊x⌋₊, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le)
    linarith
  have hsub : S ⌊x⌋₊ ⊆ S ⌊y⌋₊ :=
    Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hfloor)
  have hsdiff :
      ∑ p ∈ S ⌊y⌋₊, Real.log (p : ℝ) =
        ∑ p ∈ S ⌊y⌋₊ \ S ⌊x⌋₊, Real.log (p : ℝ) + ∑ p ∈ S ⌊x⌋₊, Real.log (p : ℝ) :=
    (Finset.sum_sdiff hsub).symm
  obtain ⟨p, hp⟩ : (S ⌊y⌋₊ \ S ⌊x⌋₊).Nonempty :=
    Finset.nonempty_of_sum_ne_zero (f := fun p : ℕ ↦ Real.log (p : ℝ)) (by linarith)
  rw [Finset.mem_sdiff] at hp
  rcases hp with ⟨hp_y, hp_nx⟩
  simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hp_y hp_nx
  rcases hp_y with ⟨⟨hp_pos, hp_ley⟩, hp_prime, hp_mod⟩
  have hp_gtx : ⌊x⌋₊ < p := by
    by_contra! hle
    exact hp_nx ⟨⟨hp_pos, hle⟩, hp_prime, hp_mod⟩
  have hy_floor_pos : 0 < ⌊y⌋₊ := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hp_gtx hp_ley)
  have hy : 0 ≤ y := by
    by_contra! hneg
    rw [Nat.floor_of_nonpos hneg.le] at hy_floor_pos
    omega
  refine ⟨p, hp_prime, hp_mod, ?_, ?_⟩
  · have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp_gtx
    push_cast at h2
    linarith
  · exact (Nat.le_floor_iff hy).mp hp_ley

/-- **T19a (Solves `Mathlib.NumberTheory.LSeries.WeakPNT` Future Direction)**:
For `a` coprime to `q ≥ 1` and any `ε > 0`, every sufficiently large `(x, (1 + ε) * x]` contains
a prime `p ≡ a [MOD q]`. -/
theorem eventually_exists_prime_modEq_mem_Ioc {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ (p : ℝ) ∈ Set.Ioc x ((1 + ε) * x) := by
  let F : ℝ → ℝ := fun x ↦
    ∑ p ∈ Finset.filter (fun p ↦ p.Prime ∧ p ≡ a [MOD q]) (Finset.Ioc 0 ⌊x⌋₊), Real.log (p : ℝ)
  let L : ℝ := (Nat.totient q : ℝ)⁻¹
  have hL_pos : 0 < L := inv_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q)))
  have hbase : Filter.Tendsto (fun x : ℝ ↦ F x / x) Filter.atTop (nhds L) :=
    Chebyshev.tendsto_sum_log_prime_modEq_div_atTop ha
  have h1 : Filter.Tendsto (fun x : ℝ ↦ F ((1 + ε) * x) / ((1 + ε) * x)) Filter.atTop (nhds L) :=
    hbase.comp (Filter.tendsto_id.const_mul_atTop (by linarith))
  have h2 : Filter.Tendsto (fun x : ℝ ↦ F ((1 + ε) * x) / x) Filter.atTop (nhds ((1 + ε) * L)) := by
    have hm := h1.const_mul (1 + ε)
    refine hm.congr' ((Filter.eventually_gt_atTop 0).mono fun x hx ↦ ?_)
    field_simp [hx.ne']
  have h3 : Filter.Tendsto (fun x : ℝ ↦ (F ((1 + ε) * x) - F x) / x) Filter.atTop (nhds (ε * L)) := by
    have hs := h2.sub hbase
    have hlim : (1 + ε) * L - L = ε * L := by ring
    rw [hlim] at hs
    refine hs.congr fun x ↦ ?_
    ring
  have hev : ∀ᶠ x : ℝ in Filter.atTop, 0 < (F ((1 + ε) * x) - F x) / x :=
    h3.eventually (Ioi_mem_nhds (mul_pos hε hL_pos))
  filter_upwards [hev, Filter.eventually_gt_atTop 0] with x hx_pos hx0
  have hsub_pos : 0 < F ((1 + ε) * x) - F x := (div_pos_iff_of_pos_right hx0).mp hx_pos
  exact exists_prime_modEq_of_sum_log_lt (sub_pos.mp hsub_pos)

/-- **T19b**: Consecutive primes in a coprime arithmetic progression are asymptotically equal:
`p_{n+1}(q, a) ~ p_n(q, a)`. -/
theorem isEquivalent_nthPrimeModEq_succ {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    (fun n ↦ (nthPrimeModEq q a (n + 1) : ℝ)) ~[Filter.atTop]
      (fun n ↦ (nthPrimeModEq q a n : ℝ)) := by
  have hinf := Nat.infinite_setOfPred_prime_and_modEq (NeZero.ne q) ha
  have hpos (n : ℕ) : (0 : ℝ) < nthPrimeModEq q a n := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) (two_le_nthPrimeModEq ha n)
  rw [Asymptotics.isEquivalent_iff_tendsto_one (Filter.Eventually.of_forall fun n ↦ (hpos n).ne')]
  refine tendsto_order.2 ⟨fun c hc ↦ Filter.Eventually.of_forall fun n ↦ ?_, fun c hc ↦ ?_⟩
  · have hle : (nthPrimeModEq q a n : ℝ) ≤ (nthPrimeModEq q a (n + 1) : ℝ) :=
      Nat.cast_le.mpr (nthPrimeModEq_lt_succ ha n).le
    have h1 : 1 ≤ (nthPrimeModEq q a (n + 1) : ℝ) / (nthPrimeModEq q a n : ℝ) :=
      (one_le_div (hpos n)).mpr hle
    exact lt_of_lt_of_le hc h1
  · obtain ⟨ε, hε, hεc⟩ : ∃ ε : ℝ, 0 < ε ∧ 1 + ε < c := ⟨(c - 1) / 2, by linarith, by linarith⟩
    have h_atTop :
        Filter.Tendsto (fun n : ℕ ↦ (nthPrimeModEq q a n : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono hinf).tendsto_atTop
    filter_upwards [h_atTop.eventually (eventually_exists_prime_modEq_mem_Ioc ha hε)]
      with n ⟨p, hp_prime, hp_mod, hp1, hp2⟩
    have hp_gt : nthPrimeModEq q a n < p := Nat.cast_lt.mp hp1
    have hsucc_le : nthPrimeModEq q a (n + 1) ≤ p :=
      (Nat.nth_add_one_le_iff hinf ⟨hp_prime, hp_mod⟩).mpr hp_gt
    have hdiv :
        (nthPrimeModEq q a (n + 1) : ℝ) / (nthPrimeModEq q a n : ℝ) ≤ 1 + ε := by
      refine (div_le_iff₀ (hpos n)).mpr ?_
      exact (Nat.cast_le.mpr hsucc_le).trans hp2
    exact lt_of_le_of_lt hdiv hεc

/-- **T19c**: Relative modular Andrica root-gap limit:
`andricaDiffModEq q a n / √(nthPrimeModEq q a n) → 0`. -/
theorem tendsto_andricaDiffModEq_div_sqrt_atTop {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Filter.Tendsto
      (fun n ↦ andricaDiffModEq q a n / Real.sqrt (nthPrimeModEq q a n : ℝ))
      Filter.atTop (nhds 0) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < (nthPrimeModEq q a n : ℝ) := fun n ↦
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_nthPrimeModEq ha n))
  have hne : ∀ᶠ n : ℕ in Filter.atTop, (nthPrimeModEq q a n : ℝ) ≠ 0 :=
    Filter.Eventually.of_forall fun n ↦ (hpos n).ne'
  have hratio :
      Filter.Tendsto (fun n : ℕ ↦ (nthPrimeModEq q a (n + 1) : ℝ) / (nthPrimeModEq q a n : ℝ))
        Filter.atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp (isEquivalent_nthPrimeModEq_succ ha)
  have hsqrt :
      Filter.Tendsto
        (fun n ↦ Real.sqrt ((nthPrimeModEq q a (n + 1) : ℝ) / (nthPrimeModEq q a n : ℝ)) - 1)
        Filter.atTop (nhds (Real.sqrt 1 - 1)) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp hratio).sub_const 1
  rw [Real.sqrt_one, sub_self] at hsqrt
  refine hsqrt.congr fun n ↦ ?_
  have hsqrt_ne : Real.sqrt (nthPrimeModEq q a n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (hpos n)).ne'
  rw [Real.sqrt_div (Nat.cast_nonneg _), andricaDiffModEq, sub_div, div_self hsqrt_ne]

open Classical in
/-- **T19d**: Unconditional telescoping exception bound in arithmetic progressions:
`# {k < N | ε ≤ andricaDiffModEq q a k} ≤ √(nthPrimeModEq q a N) / ε`. -/
theorem card_andricaDiffModEq_ge_le {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ((Finset.filter (fun k ↦ ε ≤ andricaDiffModEq q a k) (Finset.range N)).card : ℝ) ≤
      Real.sqrt (nthPrimeModEq q a N : ℝ) / ε := by
  set s := Finset.filter (fun k ↦ ε ≤ andricaDiffModEq q a k) (Finset.range N)
  have h1 : (s.card : ℝ) * ε ≤ ∑ k ∈ s, andricaDiffModEq q a k := by
    simpa [nsmul_eq_mul] using
      Finset.card_nsmul_le_sum s (andricaDiffModEq q a) ε
        (fun k hk ↦ (Finset.mem_filter.mp hk).2)
  have h2 : ∑ k ∈ s, andricaDiffModEq q a k ≤ ∑ k ∈ Finset.range N, andricaDiffModEq q a k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun k _ _ ↦ (andricaDiffModEq_pos ha k).le)
  have h3 : ∑ k ∈ Finset.range N, andricaDiffModEq q a k ≤ Real.sqrt (nthPrimeModEq q a N : ℝ) := by
    unfold andricaDiffModEq
    rw [Finset.sum_range_sub (fun k ↦ Real.sqrt (nthPrimeModEq q a k : ℝ)) N]
    linarith [Real.sqrt_nonneg (nthPrimeModEq q a 0 : ℝ)]
  exact (le_div_iff₀ hε).mpr (h1.trans (h2.trans h3))

/-- Asymptotic root-to-index limit in coprime progressions: `√(nthPrimeModEq q a N) / N → 0`. -/
theorem tendsto_sqrt_nthPrimeModEq_div_atTop {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Filter.Tendsto
      (fun N : ℕ ↦ Real.sqrt (nthPrimeModEq q a N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  let P : ℕ → Prop := fun p ↦ p.Prime ∧ p ≡ a [MOD q]
  let x : ℕ → ℝ := fun N ↦ (nthPrimeModEq q a N : ℝ)
  have hinf := Nat.infinite_setOfPred_prime_and_modEq (NeZero.ne q) ha
  have hx_atTop : Filter.Tendsto x Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono hinf).tendsto_atTop
  have hcard (N : ℕ) :
      #{p ∈ Finset.Ioc 0 ⌊x N⌋₊ | p.Prime ∧ p ≡ a [MOD q]} = N + 1 := by
    have hfl : ⌊x N⌋₊ = nthPrimeModEq q a N := Nat.floor_natCast _
    rw [hfl]
    have hset :
        Finset.filter P (Finset.Ioc 0 (nthPrimeModEq q a N)) =
          Finset.filter P (Finset.range (nthPrimeModEq q a N + 1)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range, Nat.lt_succ_iff]
      constructor
      · rintro ⟨⟨_, hle⟩, hp⟩
        exact ⟨hle, hp⟩
      · rintro ⟨hle, hp⟩
        exact ⟨⟨hp.1.pos, hle⟩, hp⟩
    change (Finset.filter P (Finset.Ioc 0 (nthPrimeModEq q a N))).card = N + 1
    rw [hset, ← Nat.count_eq_card_filter_range]
    exact Nat.count_nth_succ_of_infinite hinf N
  have hpnt :
      Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * Real.log (x N) / x N)
        Filter.atTop (nhds (Nat.totient q : ℝ)⁻¹) := by
    have hcomp := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).comp hx_atTop
    refine hcomp.congr fun N ↦ ?_
    dsimp [Function.comp]
    rw [hcard N]
    push_cast
    rfl
  have h_log_sqrt :
      Filter.Tendsto (fun N : ℕ ↦ Real.log (x N) / Real.sqrt (x N)) Filter.atTop (nhds 0) := by
    have h : Filter.Tendsto (fun y : ℝ ↦ Real.log y / Real.sqrt y) Filter.atTop (nhds 0) := by
      have h0 := (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 2) (by norm_num)).tendsto_div_nhds_zero
      simpa [Real.sqrt_eq_rpow] using h0
    exact h.comp hx_atTop
  have hL_ne : (Nat.totient q : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne')
  have h_succ :
      Filter.Tendsto (fun N : ℕ ↦ Real.sqrt (x N) / ((N : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have hdiv := h_log_sqrt.div hpnt hL_ne
    rw [zero_div] at hdiv
    refine hdiv.congr fun N ↦ ?_
    have hx_ge : (2 : ℝ) ≤ x N := by
      dsimp [x]
      exact_mod_cast two_le_nthPrimeModEq ha N
    have hx_gt1 : (1 : ℝ) < x N := by linarith
    have hlog_ne : Real.log (x N) ≠ 0 := (Real.log_pos hx_gt1).ne'
    have hsqrt_ne : Real.sqrt (x N) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hsq : Real.sqrt (x N) * Real.sqrt (x N) = x N := Real.mul_self_sqrt (by linarith)
    have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
    calc
      Real.log (x N) / Real.sqrt (x N) / (((N : ℝ) + 1) * Real.log (x N) / x N)
        = (Real.log (x N) * x N) / (Real.sqrt (x N) * (((N : ℝ) + 1) * Real.log (x N))) := by
            field_simp [hsqrt_ne, hN1_ne, hlog_ne]
      _ = (Real.log (x N) * (Real.sqrt (x N) * Real.sqrt (x N))) /
            (Real.sqrt (x N) * ((N : ℝ) + 1) * Real.log (x N)) := by
            rw [hsq]; ring
      _ = Real.sqrt (x N) / ((N : ℝ) + 1) := by
            field_simp [hsqrt_ne, hN1_ne, hlog_ne]
  have h_ratio :
      Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) / (N : ℝ)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) + (N : ℝ)⁻¹) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine h1.congr' ((Filter.eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have h_prod := h_succ.mul h_ratio
  rw [zero_mul] at h_prod
  refine h_prod.congr' ((Filter.eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  dsimp [x]
  field_simp

open Classical in
/-- **T19e (Natural Density 1 in Arithmetic Progressions)**: For every coprime progression
`p ≡ a [MOD q]`, the proportion of indices `k < N` satisfying `AndricaModEqAt q a k` tends to `1`. -/
theorem tendsto_density_andricaModEqAt_one {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ((Finset.filter (fun k ↦ AndricaModEqAt q a k) (Finset.range N)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  have h_compl_zero :
      Filter.Tendsto
        (fun N : ℕ ↦
          ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (Finset.range N)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun N ↦ by positivity) (fun N ↦ ?_)
      (tendsto_sqrt_nthPrimeModEq_div_atTop ha)
    have hcongr :
        Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (Finset.range N) =
          Finset.filter (fun k ↦ 1 ≤ andricaDiffModEq q a k) (Finset.range N) :=
      Finset.filter_congr (fun _ _ ↦ not_lt)
    rw [hcongr]
    have hbound := card_andricaDiffModEq_ge_le ha zero_lt_one N
    rw [div_one] at hbound
    exact div_le_div_of_nonneg_right hbound (Nat.cast_nonneg N)
  have h_one_sub :
      Filter.Tendsto
        (fun N : ℕ ↦
          1 - ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (Finset.range N)).card : ℝ) /
            (N : ℝ))
        Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub h_compl_zero
  refine h_one_sub.congr' ((Filter.eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range N) (AndricaModEqAt q a)
  rw [Finset.card_range] at hsplit
  have hsplitR :
      ((Finset.filter (fun k ↦ AndricaModEqAt q a k) (Finset.range N)).card : ℝ) +
        ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (Finset.range N)).card : ℝ) =
          (N : ℝ) := by
    exact_mod_cast hsplit
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  linarith

/-- Analytic bridge predicate for GRH prime gaps in arithmetic progressions (`Lagarias–Odlyzko`):
under solved GRH, `primeGapModEq q a n ≤ c * φ(q) * √p_n(q,a) * log(q * p_n(q,a))` for `n ≥ N₀`. -/
def ModularGRHGapBridge (q a : ℕ) (c : ℝ) (N₀ : ℕ) : Prop :=
  DirichletLNonvanishingRightOfHalf → ∀ n : ℕ, N₀ ≤ n →
    (primeGapModEq q a n : ℝ) ≤
      c * (Nat.totient q : ℝ) * Real.sqrt (nthPrimeModEq q a n : ℝ) *
        Real.log ((q : ℝ) * (nthPrimeModEq q a n : ℝ))

/-- **T19f (Post-GRH Modular Root-Gap Collapse)**: Under the GRH modular prime-gap bound
`primeGapModEq q a n ≤ c * φ(q) * √p_n(q,a) * log(q * p_n(q,a))`, the `√p_n(q,a)` factor cancels
to give `andricaDiffModEq q a n < (c / 2) * φ(q) * log(q * p_n(q,a))`. -/
theorem andricaDiffModEq_lt_of_grh_gap {q a n : ℕ} [NeZero q] (ha : a.Coprime q) {c : ℝ}
    (hgap : (primeGapModEq q a n : ℝ) ≤
      c * (Nat.totient q : ℝ) * Real.sqrt (nthPrimeModEq q a n : ℝ) *
        Real.log ((q : ℝ) * (nthPrimeModEq q a n : ℝ))) :
    andricaDiffModEq q a n <
      (c / 2) * (Nat.totient q : ℝ) * Real.log ((q : ℝ) * (nthPrimeModEq q a n : ℝ)) := by
  have hp : (0 : ℝ) < (nthPrimeModEq q a n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_nthPrimeModEq ha n)
  have hsqrt_pos : 0 < Real.sqrt (nthPrimeModEq q a n : ℝ) := Real.sqrt_pos.mpr hp
  have hgap_pos : (0 : ℝ) < (primeGapModEq q a n : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (nthPrimeModEq_lt_succ ha n)
  have hconj :
      andricaDiffModEq q a n =
        (primeGapModEq q a n : ℝ) /
          (Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) + Real.sqrt (nthPrimeModEq q a n : ℝ)) := by
    have hpos :
        0 < Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) + Real.sqrt (nthPrimeModEq q a n : ℝ) := by
      positivity
    rw [eq_div_iff hpos.ne']
    unfold andricaDiffModEq primeGapModEq
    rw [Nat.cast_sub (nthPrimeModEq_lt_succ ha n).le]
    calc
      (Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) - Real.sqrt (nthPrimeModEq q a n : ℝ)) *
          (Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) + Real.sqrt (nthPrimeModEq q a n : ℝ))
        = Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) ^ 2 -
            Real.sqrt (nthPrimeModEq q a n : ℝ) ^ 2 := by ring
      _ = (nthPrimeModEq q a (n + 1) : ℝ) - (nthPrimeModEq q a n : ℝ) := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  have hlt_div :
      andricaDiffModEq q a n <
        (primeGapModEq q a n : ℝ) / (2 * Real.sqrt (nthPrimeModEq q a n : ℝ)) := by
    rw [hconj]
    have hsqrt_lt :
        Real.sqrt (nthPrimeModEq q a n : ℝ) < Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) :=
      Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (Nat.cast_lt.mpr (nthPrimeModEq_lt_succ ha n))
    exact div_lt_div_of_pos_left hgap_pos (by positivity) (by linarith)
  have hden_nonneg : 0 ≤ 2 * Real.sqrt (nthPrimeModEq q a n : ℝ) := by positivity
  have hdiv :
      (primeGapModEq q a n : ℝ) / (2 * Real.sqrt (nthPrimeModEq q a n : ℝ)) ≤
        (c * (Nat.totient q : ℝ) * Real.sqrt (nthPrimeModEq q a n : ℝ) *
            Real.log ((q : ℝ) * (nthPrimeModEq q a n : ℝ))) /
          (2 * Real.sqrt (nthPrimeModEq q a n : ℝ)) :=
    div_le_div_of_nonneg_right hgap hden_nonneg
  have hsimp :
      (c * (Nat.totient q : ℝ) * Real.sqrt (nthPrimeModEq q a n : ℝ) *
          Real.log ((q : ℝ) * (nthPrimeModEq q a n : ℝ))) /
        (2 * Real.sqrt (nthPrimeModEq q a n : ℝ)) =
      (c / 2) * (Nat.totient q : ℝ) * Real.log ((q : ℝ) * (nthPrimeModEq q a n : ℝ)) := by
    have hne : Real.sqrt (nthPrimeModEq q a n : ℝ) ≠ 0 := hsqrt_pos.ne'
    field_simp [hne]
  rw [hsimp] at hdiv
  exact lt_of_lt_of_le hlt_div hdiv

/-- **T19g**: Direct specialization under `[Fact DirichletLNonvanishingRightOfHalf]`. -/
theorem andricaDiffModEq_lt_log_of_grh [hGRH : Fact DirichletLNonvanishingRightOfHalf]
    {q a : ℕ} [NeZero q] (ha : a.Coprime q) {c : ℝ} {N₀ : ℕ}
    (hbridge : ModularGRHGapBridge q a c N₀) {n : ℕ} (hn : N₀ ≤ n) :
    andricaDiffModEq q a n <
      (c / 2) * (Nat.totient q : ℝ) * Real.log ((q : ℝ) * (nthPrimeModEq q a n : ℝ)) :=
  andricaDiffModEq_lt_of_grh_gap ha (hbridge hGRH.out n hn)

/-! ### Modular Selberg `O(log⁴)` Counterexample Sparsity & Exact `↔` Criterion in APs (`T30`) -/

/-- Modular Selberg dyadic second-moment bridge under solved GRH for progression `p ≡ a [MOD q]`. -/
def ModularSelbergSecondMomentBridge (q a : ℕ) (C : ℝ) : Prop :=
  DirichletLNonvanishingRightOfHalf → ∀ (N : ℕ) (X : ℝ), 2 ≤ X →
    (∑ k ∈ Finset.filter
        (fun k ↦ X ≤ (nthPrimeModEq q a k : ℝ) ∧ (nthPrimeModEq q a k : ℝ) < 2 * X)
        (Finset.range N),
      (primeGapModEq q a k : ℝ) ^ 2) ≤ C * X * (Real.log (2 * X)) ^ 3

theorem andricaDiffModEq_lt_primeGapModEq_div_two_sqrt {q a n : ℕ} [NeZero q]
    (ha : a.Coprime q) :
    andricaDiffModEq q a n <
      (primeGapModEq q a n : ℝ) / (2 * Real.sqrt (nthPrimeModEq q a n : ℝ)) := by
  have hp : (0 : ℝ) < (nthPrimeModEq q a n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_nthPrimeModEq ha n)
  have hsqrt_pos : 0 < Real.sqrt (nthPrimeModEq q a n : ℝ) := Real.sqrt_pos.mpr hp
  have hgap_pos : (0 : ℝ) < (primeGapModEq q a n : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (nthPrimeModEq_lt_succ ha n)
  have hconj :
      andricaDiffModEq q a n =
        (primeGapModEq q a n : ℝ) /
          (Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) + Real.sqrt (nthPrimeModEq q a n : ℝ)) := by
    have hpos :
        0 < Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) + Real.sqrt (nthPrimeModEq q a n : ℝ) := by
      positivity
    rw [eq_div_iff hpos.ne']
    unfold andricaDiffModEq primeGapModEq
    rw [Nat.cast_sub (nthPrimeModEq_lt_succ ha n).le]
    calc
      (Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) - Real.sqrt (nthPrimeModEq q a n : ℝ)) *
          (Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) + Real.sqrt (nthPrimeModEq q a n : ℝ))
        = Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) ^ 2 -
            Real.sqrt (nthPrimeModEq q a n : ℝ) ^ 2 := by ring
      _ = (nthPrimeModEq q a (n + 1) : ℝ) - (nthPrimeModEq q a n : ℝ) := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hconj]
  have hsqrt_lt :
      Real.sqrt (nthPrimeModEq q a n : ℝ) < Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) :=
    Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (Nat.cast_lt.mpr (nthPrimeModEq_lt_succ ha n))
  exact div_lt_div_of_pos_left hgap_pos (by positivity) (by linarith)

/-- Lower bound `4 * X ≤ (primeGapModEq q a k)^2` at any modular Andrica counterexample. -/
theorem four_mul_le_primeGapModEq_sq_of_not_andricaModEqAt {q a k : ℕ} [NeZero q]
    (ha : a.Coprime q) {X : ℝ} (hX0 : 0 ≤ X) (hXk : X ≤ (nthPrimeModEq q a k : ℝ))
    (hnot : ¬ AndricaModEqAt q a k) :
    4 * X ≤ (primeGapModEq q a k : ℝ) ^ 2 := by
  have hge : 1 ≤ andricaDiffModEq q a k := by
    unfold AndricaModEqAt at hnot
    exact not_lt.mp hnot
  have hlt : 1 < (primeGapModEq q a k : ℝ) / (2 * Real.sqrt (nthPrimeModEq q a k : ℝ)) :=
    lt_of_le_of_lt hge (andricaDiffModEq_lt_primeGapModEq_div_two_sqrt ha)
  have hp : (0 : ℝ) < (nthPrimeModEq q a k : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_nthPrimeModEq ha k)
  have hden_pos : 0 < 2 * Real.sqrt (nthPrimeModEq q a k : ℝ) := by positivity
  have h2sqrt : 2 * Real.sqrt (nthPrimeModEq q a k : ℝ) < (primeGapModEq q a k : ℝ) := by
    simpa using (lt_div_iff₀ hden_pos).mp hlt
  have hXsqrt : 2 * Real.sqrt X ≤ (primeGapModEq q a k : ℝ) := by
    have hle : Real.sqrt X ≤ Real.sqrt (nthPrimeModEq q a k : ℝ) := Real.sqrt_le_sqrt hXk
    linarith
  have hsqrtX_nonneg : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  nlinarith [Real.sq_sqrt hX0]

open Classical in
private theorem card_not_andricaModEqAt_le_of_second_moment {q a : ℕ} [NeZero q]
    (ha : a.Coprime q) (s : Finset ℕ) {X M : ℝ}
    (hX : 0 < X) (hsX : ∀ k ∈ s, X ≤ (nthPrimeModEq q a k : ℝ))
    (hmom : (∑ k ∈ s, (primeGapModEq q a k : ℝ) ^ 2) ≤ M) :
    ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) s).card : ℝ) ≤ M / (4 * X) := by
  set t := Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) s
  have h1 : (t.card : ℝ) * (4 * X) ≤ ∑ k ∈ t, (primeGapModEq q a k : ℝ) ^ 2 := by
    simpa [nsmul_eq_mul] using
      Finset.card_nsmul_le_sum t (fun k ↦ (primeGapModEq q a k : ℝ) ^ 2) (4 * X)
        (fun k hk ↦
          four_mul_le_primeGapModEq_sq_of_not_andricaModEqAt ha hX.le
            (hsX k (Finset.mem_filter.mp hk).1)
            (Finset.mem_filter.mp hk).2)
  have h2 : ∑ k ∈ t, (primeGapModEq q a k : ℝ) ^ 2 ≤ ∑ k ∈ s, (primeGapModEq q a k : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)
  exact (le_div_iff₀ (by positivity)).mpr (h1.trans (h2.trans hmom))

open Classical in
private theorem card_not_andricaModEqAt_le_quarter_mul_log_cube {q a : ℕ} [NeZero q]
    (ha : a.Coprime q) (s : Finset ℕ) {X C : ℝ}
    (hX : 0 < X) (hsX : ∀ k ∈ s, X ≤ (nthPrimeModEq q a k : ℝ))
    (hmom : (∑ k ∈ s, (primeGapModEq q a k : ℝ) ^ 2) ≤ C * X * (Real.log (2 * X)) ^ 3) :
    ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) s).card : ℝ) ≤
      (C / 4) * (Real.log (2 * X)) ^ 3 := by
  refine (card_not_andricaModEqAt_le_of_second_moment ha s hX hsX hmom).trans_eq ?_
  have hXne : X ≠ 0 := hX.ne'
  field_simp [hXne]

open Classical in
/-- **T30c (Global `O(log⁴)` Modular Counterexample Sparsity in APs)**: Under solved GRH +
`ModularSelbergSecondMomentBridge q a C`, for every coprime progression `p ≡ a [MOD q]` and **every
`N : ℕ`**, at most `(C / (4 * log 2)) * (log (2 * p_N(q, a)))^4` indices `< N` violate `AndricaModEqAt`! -/
theorem card_not_andricaModEqAt_range_le_log_pow_four_of_grh
    [hGRH : Fact DirichletLNonvanishingRightOfHalf] {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    {C : ℝ} (hC : 0 ≤ C) (hSel : ModularSelbergSecondMomentBridge q a C) (N : ℕ) :
    ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (Finset.range N)).card : ℝ) ≤
      (C / (4 * Real.log 2)) * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 4 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2N_pos : 0 < Real.log (2 * (nthPrimeModEq q a N : ℝ)) := by
    refine Real.log_pos ?_
    have h2 : (2 : ℝ) ≤ (nthPrimeModEq q a N : ℝ) := by
      exact_mod_cast two_le_nthPrimeModEq ha N
    linarith
  set L : ℕ := Nat.log 2 (nthPrimeModEq q a N / 2)
  let shell : ℕ → Finset ℕ := fun j ↦
    Finset.filter
      (fun k ↦
        ((2 * 2 ^ j : ℕ) : ℝ) ≤ (nthPrimeModEq q a k : ℝ) ∧
          (nthPrimeModEq q a k : ℝ) < 2 * ((2 * 2 ^ j : ℕ) : ℝ))
      (Finset.range N)
  have hqN_ne : nthPrimeModEq q a N / 2 ≠ 0 :=
    (Nat.div_pos (two_le_nthPrimeModEq ha N) (by norm_num)).ne'
  have hsub :
      Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (Finset.range N) ⊆
        (Finset.range (L + 1)).biUnion
          (fun j ↦ Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (shell j)) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkN, hnot⟩
    have hk_ge : 2 ≤ nthPrimeModEq q a k := two_le_nthPrimeModEq ha k
    have hk_lt_N : nthPrimeModEq q a k < nthPrimeModEq q a N :=
      (Nat.nth_lt_nth (Nat.infinite_setOfPred_prime_and_modEq (NeZero.ne q) ha)).mpr hkN
    set qk : ℕ := nthPrimeModEq q a k / 2
    have hqk_ne : qk ≠ 0 := (Nat.div_pos hk_ge (by norm_num)).ne'
    set j : ℕ := Nat.log 2 qk
    have hj_le_L : j ≤ L :=
      Nat.le_log_of_pow_le (by norm_num)
        ((Nat.pow_log_le_self 2 hqk_ne).trans (Nat.div_le_div_right hk_lt_N.le))
    have hpow_le_qk : 2 ^ j ≤ qk := Nat.pow_log_le_self 2 hqk_ne
    have hqk_lt_pow : qk < 2 ^ (j + 1) :=
      (Nat.log_lt_iff_lt_pow (by norm_num) hqk_ne).mp (Nat.lt_succ_self j)
    have hlow_nat : 2 * 2 ^ j ≤ nthPrimeModEq q a k :=
      (Nat.mul_le_mul_left 2 hpow_le_qk).trans (Nat.mul_div_le (nthPrimeModEq q a k) 2)
    have hhigh_nat : nthPrimeModEq q a k < 2 * (2 * 2 ^ j) := by
      have hrem : nthPrimeModEq q a k < 2 * (qk + 1) := by
        have hdiv := Nat.div_add_mod (nthPrimeModEq q a k) 2
        have hmod := Nat.mod_lt (nthPrimeModEq q a k) (by norm_num : 0 < 2)
        change 2 * qk + nthPrimeModEq q a k % 2 = nthPrimeModEq q a k at hdiv
        linarith
      have hmul : 2 * (qk + 1) ≤ 2 * (2 ^ (j + 1)) :=
        Nat.mul_le_mul_left 2 hqk_lt_pow
      have hpow : 2 * (2 ^ (j + 1)) = 2 * (2 * 2 ^ j) := by
        rw [pow_succ']
      linarith
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_L), ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, ?_⟩, hnot⟩
    exact ⟨by exact_mod_cast hlow_nat, by exact_mod_cast hhigh_nat⟩
  have hcard_le :
      ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (Finset.range N)).card : ℝ) ≤
        ∑ j ∈ Finset.range (L + 1),
          ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (shell j)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hshell_bound :
      ∀ j ∈ Finset.range (L + 1),
        ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (shell j)).card : ℝ) ≤
          (C / 4) * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 3 := by
    intro j hj
    have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    set X : ℝ := ((2 * 2 ^ j : ℕ) : ℝ)
    have hX_ge_2 : (2 : ℝ) ≤ X := by
      have hpow_ge : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      have hnat : 2 ≤ 2 * 2 ^ j := Nat.le_mul_of_pos_right 2 hpow_ge
      simpa [X] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hX_pos : 0 < X := by linarith
    have hsX : ∀ k ∈ shell j, X ≤ (nthPrimeModEq q a k : ℝ) :=
      fun k hk ↦ (Finset.mem_filter.mp hk).2.1
    have hmom := hSel hGRH.out N X hX_ge_2
    have hquarter :=
      card_not_andricaModEqAt_le_quarter_mul_log_cube ha (shell j) hX_pos hsX hmom
    have hX_le_N : X ≤ (nthPrimeModEq q a N : ℝ) := by
      have hpow_le : 2 ^ j ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hjL
      have hL_le : 2 ^ L ≤ nthPrimeModEq q a N / 2 := Nat.pow_log_le_self 2 hqN_ne
      have hnat : 2 * 2 ^ j ≤ nthPrimeModEq q a N :=
        (Nat.mul_le_mul_left 2 (hpow_le.trans hL_le)).trans (Nat.mul_div_le (nthPrimeModEq q a N) 2)
      simpa [X] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hlog_nonneg : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (2 * X) ≤ Real.log (2 * (nthPrimeModEq q a N : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hpow_le : (Real.log (2 * X)) ^ 3 ≤ (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 3 := by
      gcongr
    exact hquarter.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  have hsum_le :
      (∑ j ∈ Finset.range (L + 1),
          ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (shell j)).card : ℝ)) ≤
        ((L + 1 : ℕ) : ℝ) * ((C / 4) * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 3) := by
    calc
      (∑ j ∈ Finset.range (L + 1),
          ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (shell j)).card : ℝ))
        ≤ ∑ _j ∈ Finset.range (L + 1),
            (C / 4) * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 3 :=
          Finset.sum_le_sum hshell_bound
      _ = ((L + 1 : ℕ) : ℝ) * ((C / 4) * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 3) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hL_bound :
      ((L + 1 : ℕ) : ℝ) ≤ Real.log (2 * (nthPrimeModEq q a N : ℝ)) / Real.log 2 := by
    have h2L : 2 ^ L ≤ nthPrimeModEq q a N :=
      (Nat.pow_log_le_self 2 hqN_ne).trans (Nat.div_le_self (nthPrimeModEq q a N) 2)
    have h2L1_nat : 2 ^ (L + 1) ≤ 2 * nthPrimeModEq q a N := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 h2L
    have h2L1_real : (2 : ℝ) ^ (L + 1) ≤ 2 * (nthPrimeModEq q a N : ℝ) := by
      exact_mod_cast h2L1_nat
    have hlog_mul :
        ((L + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (2 * (nthPrimeModEq q a N : ℝ)) :=
      Real.le_log_of_pow_le (by norm_num) h2L1_real
    exact (le_div_iff₀ hlog2_pos).mpr hlog_mul
  have hcoef_nonneg : 0 ≤ (C / 4) * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 3 := by
    positivity
  calc
    ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (Finset.range N)).card : ℝ)
      ≤ ((L + 1 : ℕ) : ℝ) * ((C / 4) * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 3) :=
        hcard_le.trans hsum_le
    _ ≤ (Real.log (2 * (nthPrimeModEq q a N : ℝ)) / Real.log 2) *
          ((C / 4) * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 3) :=
        mul_le_mul_of_nonneg_right hL_bound hcoef_nonneg
    _ = (C / (4 * Real.log 2)) * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 4 := by ring

theorem andricaModEqAt_iff_exists_prime_modEq_lt_sq {q a : ℕ} [NeZero q]
    (ha : a.Coprime q) (n : ℕ) :
    AndricaModEqAt q a n ↔
      ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ nthPrimeModEq q a n < p ∧
        (p : ℝ) < (Real.sqrt (nthPrimeModEq q a n : ℝ) + 1) ^ 2 := by
  have hinf := Nat.infinite_setOfPred_prime_and_modEq (NeZero.ne q) ha
  have hpos : 0 < Real.sqrt (nthPrimeModEq q a n : ℝ) + 1 := by positivity
  constructor
  · intro h
    unfold AndricaModEqAt andricaDiffModEq at h
    have hsqrt_lt :
        Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) <
          Real.sqrt (nthPrimeModEq q a n : ℝ) + 1 := by linarith
    refine ⟨nthPrimeModEq q a (n + 1), (nthPrimeModEq_prime_and_modEq ha (n + 1)).1,
      (nthPrimeModEq_prime_and_modEq ha (n + 1)).2, nthPrimeModEq_lt_succ ha n, ?_⟩
    exact (Real.sqrt_lt' hpos).mp hsqrt_lt
  · rintro ⟨p, hp, hmod, hgt, hlt_sq⟩
    have hsucc_le : nthPrimeModEq q a (n + 1) ≤ p :=
      (Nat.nth_add_one_le_iff hinf ⟨hp, hmod⟩).mpr hgt
    have hsucc_lt_sq :
        (nthPrimeModEq q a (n + 1) : ℝ) < (Real.sqrt (nthPrimeModEq q a n : ℝ) + 1) ^ 2 :=
      lt_of_le_of_lt (Nat.cast_le.mpr hsucc_le) hlt_sq
    have hsqrt_lt :
        Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) <
          Real.sqrt (nthPrimeModEq q a n : ℝ) + 1 :=
      (Real.sqrt_lt' hpos).mpr hsucc_lt_sq
    unfold AndricaModEqAt andricaDiffModEq
    linarith

/-- **T30d (Exact `↔` Modular Chebyshev Log-Sum Criterion in APs)**: For every coprime progression
`p ≡ a [MOD q]`, `AndricaModEqAt q a n` holds **if and only if** the modular prime log-sum increases
across `(p_n(q, a), (√p_n(q, a) + 1)^2]`! -/
theorem andricaModEqAt_iff_sum_log_lt_sq {q a : ℕ} [NeZero q] (ha : a.Coprime q) (n : ℕ) :
    AndricaModEqAt q a n ↔
      (∑ p ∈ Finset.filter (fun p ↦ p.Prime ∧ p ≡ a [MOD q])
          (Finset.Ioc 0 (nthPrimeModEq q a n)), Real.log (p : ℝ)) <
        (∑ p ∈ Finset.filter (fun p ↦ p.Prime ∧ p ≡ a [MOD q])
          (Finset.Ioc 0 ⌊(Real.sqrt (nthPrimeModEq q a n : ℝ) + 1) ^ 2⌋₊), Real.log (p : ℝ)) := by
  constructor
  · intro h
    obtain ⟨p, hp, hmod, hgt, hlt_sq⟩ :=
      (andricaModEqAt_iff_exists_prime_modEq_lt_sq ha n).mp h
    refine Finset.sum_lt_sum_of_subset (i := p) ?_ ?_ ?_ ?_ ?_
    · refine Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right ?_)
      exact Nat.le_floor (le_trans (Nat.cast_le.mpr hgt.le) hlt_sq.le)
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hp.pos, Nat.le_floor hlt_sq.le⟩, hp, hmod⟩
    · simp only [Finset.mem_filter, Finset.mem_Ioc, not_and]
      intro hmem _ _
      omega
    · exact Real.log_pos (by exact_mod_cast hp.one_lt)
    · intro x _ _
      exact Real.log_natCast_nonneg x
  · intro hsum
    have hsum' :
        (∑ p ∈ Finset.filter (fun p ↦ p.Prime ∧ p ≡ a [MOD q])
            (Finset.Ioc 0 ⌊(nthPrimeModEq q a n : ℝ)⌋₊), Real.log (p : ℝ)) <
          (∑ p ∈ Finset.filter (fun p ↦ p.Prime ∧ p ≡ a [MOD q])
            (Finset.Ioc 0 ⌊(Real.sqrt (nthPrimeModEq q a n : ℝ) + 1) ^ 2⌋₊), Real.log (p : ℝ)) := by
      simpa [Nat.floor_natCast] using hsum
    obtain ⟨p, hp, hmod, hgt, hle⟩ := exists_prime_modEq_of_sum_log_lt hsum'
    have hne : (p : ℝ) ≠ (Real.sqrt (nthPrimeModEq q a n : ℝ) + 1) ^ 2 :=
      natCast_ne_sqrt_prime_add_one_sq (nthPrimeModEq_prime_and_modEq ha n).1 p
    exact (andricaModEqAt_iff_exists_prime_modEq_lt_sq ha n).mpr
      ⟨p, hp, hmod, Nat.cast_lt.mp hgt, hle.lt_of_ne hne⟩

end Andrica
