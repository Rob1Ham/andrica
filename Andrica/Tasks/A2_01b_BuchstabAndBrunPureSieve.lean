import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Task `A2_01b` — Combinatorial Brun Pure Sieve Lower Bound & Exact 1-Step Buchstab Identity

Isolated Neon proof task (`Andrica/Tasks/A2_01b_BuchstabAndBrunPureSieve.lean`).
Pure finite combinatorics foundation for Track A2 (unconditional `P₄ → P₃ → P₂` in every
sufficiently large Andrica window).

Establishes:
1. `moebius_trunc_sum_le_indicator_one` (`A2_01b.1`): For any squarefree `g ≥ 1` and any `r : ℕ`,
   `∑ d ∈ g.divisors.filter (·.primeFactors.card ≤ 2 * r + 1), (ArithmeticFunction.moebius d : ℝ) ≤ if g = 1 then 1 else 0`
   (and the even upper bound `if g = 1 then 1 else 0 ≤ ∑ d ∈ g.divisors.filter (·.primeFactors.card ≤ 2 * r), (μ d : ℝ)`).
   *Proof*: On a squarefree `g` with `k = g.primeFactors.card`, grouping divisors `d ∣ g` by `j = d.primeFactors.card` gives
   `∑_{j=0}^{m} (-1)^j * Nat.choose k j = (-1)^m * Nat.choose (k - 1) m` (for `k ≥ 1`), which is `≤ 0` when `m = 2*r + 1` is odd and `≥ 0` when `m = 2*r` is even!
2. `siftedCount_ge_brunPure` (`A2_01b.2`): For any `A : Finset ℕ` of positive integers (`∀ m ∈ A, 0 < m`),
   any squarefree `P ≥ 1`, and any `r : ℕ`,
   `∑ d ∈ P.divisors.filter (·.primeFactors.card ≤ 2 * r + 1), (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ) ≤ ((A.filter (Nat.Coprime · P)).card : ℝ)`
   and the matching even upper bound `((A.filter (Nat.Coprime · P)).card : ℝ) ≤ ∑ d ∈ P.divisors.filter (·.primeFactors.card ≤ 2 * r), (μ d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)`.
3. `siftedCount_eq_sub_sum_primes_buchstab` (`A2_01b.3` — Exact 1-Step Buchstab Identity):
   For any `A : Finset ℕ` (`∀ m ∈ A, 0 < m`) and `2 ≤ z₀ ≤ z`:
   `((A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)).card : ℝ) = ((A.filter (fun m ↦ ∀ p ∈ z₀.primesBelow, ¬ p ∣ m)).card : ℝ) - ∑ q ∈ z.primesBelow \ z₀.primesBelow, (((A.filter (q ∣ ·)).image (· / q)).filter (fun k ↦ ∀ p ∈ q.primesBelow, ¬ p ∣ k)).card`!
   *(Proof: Partition `{m ∈ A | ∀ p < z₀, ¬ p ∣ m} \ {m ∈ A | ∀ p < z, ¬ p ∣ m}` by `m.minFac`! Every element in the difference has `m ≥ 2` and `z₀ ≤ m.minFac < z`, and `m ↦ m / m.minFac` bijects the `q`-fiber onto `((A.filter (q ∣ ·)).image (· / q)).filter (fun k ↦ ∀ p ∈ q.primesBelow, ¬ p ∣ k)`!)*
4. `primeFactorsList_length_le_of_rough_lt_pow` (`A2_01b.4`):
   For any `m ≥ 1`, `z ≥ 2`, `k : ℕ`, if `∀ p ∈ z.primesBelow, ¬ p ∣ m` and `m < z ^ (k + 1)`, then
   `m.primeFactorsList.length ≤ k`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Finset ArithmeticFunction

private theorem moebius_trunc_sum_eq_alternating_choose {g : ℕ} (hg : Squarefree g) (m : ℕ) :
    (∑ d ∈ g.divisors.filter (fun d ↦ d.primeFactors.card ≤ m),
        (ArithmeticFunction.moebius d : ℤ)) =
      ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * (g.primeFactors.card.choose j : ℤ) := by
  have h1 :
      (∑ d ∈ g.divisors.filter (fun d ↦ d.primeFactors.card ≤ m),
          (ArithmeticFunction.moebius d : ℤ)) =
        ∑ s ∈ g.primeFactors.powerset.filter (fun s ↦ s.card ≤ m), (-1 : ℤ) ^ s.card := by
    refine (Finset.sum_bij (fun s _ ↦ ∏ p ∈ s, p) ?_ ?_ ?_ ?_).symm
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_powerset] at hs
      have hs_prime : ∀ p ∈ s, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hs.1 hp)
      have hpf : (∏ p ∈ s, p).primeFactors = s := Nat.primeFactors_prod hs_prime
      have hdvd : (∏ p ∈ s, p) ∣ g := by
        calc
          ∏ p ∈ s, p ∣ ∏ p ∈ g.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hs.1
          _ = g := Nat.prod_primeFactors_of_squarefree hg
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hdvd, hg.ne_zero⟩, by rw [hpf]; exact hs.2⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_filter, Finset.mem_powerset] at hs₁ hs₂
      have hs₁_prime : ∀ p ∈ s₁, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hs₁.1 hp)
      have hs₂_prime : ∀ p ∈ s₂, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hs₂.1 hp)
      have h := congrArg Nat.primeFactors heq
      rwa [Nat.primeFactors_prod hs₁_prime, Nat.primeFactors_prod hs₂_prime] at h
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      refine ⟨d.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree (hg.squarefree_of_dvd hd.1.1)⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Nat.primeFactors_mono hd.1.1 hd.1.2, hd.2⟩
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_powerset] at hs
      have hs_prime : ∀ p ∈ s, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hs.1 hp)
      have hdvd : (∏ p ∈ s, p) ∣ g := by
        calc
          ∏ p ∈ s, p ∣ ∏ p ∈ g.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hs.1
          _ = g := Nat.prod_primeFactors_of_squarefree hg
      have hsq : Squarefree (∏ p ∈ s, p) := hg.squarefree_of_dvd hdvd
      have hcard :
          cardFactors (∏ p ∈ s, p) = s.card := by
        have hωΩ :=
          (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hsq.ne_zero).mpr hsq
        rw [← hωΩ, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
          Nat.primeFactors_prod hs_prime]
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, hcard]
  rw [h1]
  have h2 :
      (∑ s ∈ g.primeFactors.powerset.filter (fun s ↦ s.card ≤ m), (-1 : ℤ) ^ s.card) =
        ∑ j ∈ Finset.range (m + 1),
          ∑ s ∈ (g.primeFactors.powerset.filter (fun s ↦ s.card ≤ m)).filter (fun s ↦ s.card = j),
            (-1 : ℤ) ^ s.card := by
    refine (Finset.sum_fiberwise_of_maps_to ?_ _).symm
    intro s hs
    rw [Finset.mem_filter] at hs
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hs.2)
  rw [h2]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfib :
      (g.primeFactors.powerset.filter (fun s ↦ s.card ≤ m)).filter (fun s ↦ s.card = j) =
        g.primeFactors.powersetCard j := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hs_sub, _⟩, hs_card⟩
      exact ⟨hs_sub, hs_card⟩
    · rintro ⟨hs_sub, hs_card⟩
      exact ⟨⟨hs_sub, hs_card.symm ▸ hj_le⟩, hs_card⟩
  rw [hfib]
  have hconst :
      ∑ s ∈ g.primeFactors.powersetCard j, (-1 : ℤ) ^ s.card =
        ∑ _s ∈ g.primeFactors.powersetCard j, (-1 : ℤ) ^ j := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [(Finset.mem_powersetCard.mp hs).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]

/-- **A2_01b.1 (Bonferroni Truncated Möbius Inequality on Squarefree Integers)**:
For any squarefree `g ≥ 1` and `r : ℕ`, the odd-truncated Möbius divisor sum is `≤ 1_{g=1}`
and the even-truncated Möbius divisor sum is `≥ 1_{g=1}`. -/
theorem moebius_trunc_sum_bounds_of_squarefree {g : ℕ} (hg : Squarefree g) (r : ℕ) :
    (∑ d ∈ g.divisors.filter (fun d ↦ d.primeFactors.card ≤ 2 * r + 1),
        (ArithmeticFunction.moebius d : ℝ)) ≤ (if g = 1 then (1 : ℝ) else 0) ∧
    (if g = 1 then (1 : ℝ) else 0) ≤
      (∑ d ∈ g.divisors.filter (fun d ↦ d.primeFactors.card ≤ 2 * r),
        (ArithmeticFunction.moebius d : ℝ)) := by
  by_cases hg1 : g = 1
  · subst hg1
    simp [Finset.filter_singleton]
  · simp only [ite_eq_right hg1]
    have hpf_ne : g.primeFactors.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hprod := Nat.prod_primeFactors_of_squarefree hg
      rw [hempty, Finset.prod_empty] at hprod
      exact hg1 hprod.symm
    have hcard_pos : 0 < g.primeFactors.card := Finset.card_pos.mpr hpf_ne
    set k := g.primeFactors.card - 1
    have hk : g.primeFactors.card = k + 1 := (Nat.sub_add_cancel hcard_pos).symm
    have hodd_int :
        (∑ d ∈ g.divisors.filter (fun d ↦ d.primeFactors.card ≤ 2 * r + 1),
            (ArithmeticFunction.moebius d : ℤ)) ≤ 0 := by
      rw [moebius_trunc_sum_eq_alternating_choose hg (2 * r + 1), hk,
        Int.alternating_sum_range_choose_eq_choose]
      have hpow : (-1 : ℤ) ^ (2 * r + 1) = -1 := by
        simp [pow_add, pow_mul]
      rw [hpow]
      have hnonneg : (0 : ℤ) ≤ (k.choose (2 * r + 1) : ℤ) := Int.natCast_nonneg _
      linarith
    have heven_int :
        (0 : ℤ) ≤
          ∑ d ∈ g.divisors.filter (fun d ↦ d.primeFactors.card ≤ 2 * r),
            (ArithmeticFunction.moebius d : ℤ) := by
      rw [moebius_trunc_sum_eq_alternating_choose hg (2 * r), hk,
        Int.alternating_sum_range_choose_eq_choose]
      have hpow : (-1 : ℤ) ^ (2 * r) = 1 := by
        simp [pow_mul]
      rw [hpow, one_mul]
      exact Int.natCast_nonneg _
    constructor
    · exact_mod_cast hodd_int
    · exact_mod_cast heven_int

private theorem sum_divisors_filter_mul_card_eq (A : Finset ℕ) {P : ℕ} (hP : P ≠ 0) (t : ℕ) :
    (∑ d ∈ P.divisors.filter (fun d ↦ d.primeFactors.card ≤ t),
        (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)) =
      ∑ m ∈ A, ∑ d ∈ (Nat.gcd m P).divisors.filter (fun d ↦ d.primeFactors.card ≤ t),
        (ArithmeticFunction.moebius d : ℝ) := by
  have hrewrite :
      (∑ d ∈ P.divisors.filter (fun d ↦ d.primeFactors.card ≤ t),
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)) =
        ∑ d ∈ P.divisors.filter (fun d ↦ d.primeFactors.card ≤ t),
          ∑ m ∈ A, (if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp
  rw [hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
  have hgcd_ne : Nat.gcd m P ≠ 0 := Nat.gcd_ne_zero_right hP
  tauto

/-- **A2_01b.2 (Combinatorial Brun Pure Sieve Lower and Upper Bounds)**:
For any `A : Finset ℕ` of positive integers, squarefree `P`, and `r : ℕ`, odd-truncated
Möbius sums lower-bound the sifted count `|A_P|` and even-truncated sums upper-bound it. -/
theorem siftedCount_bounds_brunPure (A : Finset ℕ) (hA : ∀ m ∈ A, 0 < m)
    {P : ℕ} (hP : Squarefree P) (r : ℕ) :
    (∑ d ∈ P.divisors.filter (fun d ↦ d.primeFactors.card ≤ 2 * r + 1),
        (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)) ≤
      ((A.filter (fun m ↦ Nat.Coprime m P)).card : ℝ) ∧
    ((A.filter (fun m ↦ Nat.Coprime m P)).card : ℝ) ≤
      (∑ d ∈ P.divisors.filter (fun d ↦ d.primeFactors.card ≤ 2 * r),
        (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)) := by
  have _ := hA
  rw [sum_divisors_filter_mul_card_eq A hP.ne_zero (2 * r + 1),
    sum_divisors_filter_mul_card_eq A hP.ne_zero (2 * r)]
  have hcop :
      ((A.filter (fun m ↦ Nat.Coprime m P)).card : ℝ) =
        ∑ m ∈ A, (if Nat.gcd m P = 1 then (1 : ℝ) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [Nat.coprime_iff_gcd_eq_one]
  rw [hcop]
  constructor
  · refine Finset.sum_le_sum fun m _ ↦ ?_
    exact (moebius_trunc_sum_bounds_of_squarefree (hP.squarefree_of_dvd (Nat.gcd_dvd_right m P)) r).1
  · refine Finset.sum_le_sum fun m _ ↦ ?_
    exact (moebius_trunc_sum_bounds_of_squarefree (hP.squarefree_of_dvd (Nat.gcd_dvd_right m P)) r).2

/-- **A2_01b.3 (Exact 1-Step Buchstab Identity)**:
For any `A : Finset ℕ` of positive integers and `2 ≤ z₀ ≤ z`, sifting by primes `< z` equals
sifting by primes `< z₀` minus the sum over primes `q ∈ [z₀, z)` of `q`-multiples sifted by
primes `< q`. -/
theorem siftedCount_eq_sub_sum_primes_buchstab (A : Finset ℕ) (hA : ∀ m ∈ A, 0 < m)
    {z₀ z : ℕ} (hz₀ : 2 ≤ z₀) (hz : z₀ ≤ z) :
    ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)).card : ℝ) =
      ((A.filter (fun m ↦ ∀ p ∈ z₀.primesBelow, ¬ p ∣ m)).card : ℝ) -
        ∑ q ∈ z.primesBelow \ z₀.primesBelow,
          ((((A.filter (q ∣ ·)).image (· / q)).filter
            (fun k ↦ ∀ p ∈ q.primesBelow, ¬ p ∣ k)).card : ℝ) := by
  have _ := hz₀
  let A₀ := A.filter (fun m ↦ ∀ p ∈ z₀.primesBelow, ¬ p ∣ m)
  let Az := A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)
  have hsub : Az ⊆ A₀ := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    refine ⟨hm.1, fun p hp ↦ hm.2 p ?_⟩
    rw [Nat.mem_primesBelow] at hp ⊢
    exact ⟨lt_of_lt_of_le hp.1 hz, hp.2⟩
  have hcard_split : A₀.card = Az.card + (A₀ \ Az).card := by
    rw [add_comm]
    exact (Finset.card_sdiff_add_card_eq_card hsub).symm
  have hmaps : ∀ m ∈ A₀ \ Az, m.minFac ∈ z.primesBelow \ z₀.primesBelow := by
    intro m hm
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hm
    rcases hm with ⟨⟨hmA, hm₀⟩, hm_not_z⟩
    have hm_ex : ∃ p ∈ z.primesBelow, p ∣ m := by
      by_contra hnone
      push Not at hnone
      exact hm_not_z ⟨hmA, hnone⟩
    obtain ⟨p, hpz, hpm⟩ := hm_ex
    have hp_prime : p.Prime := Nat.prime_of_mem_primesBelow hpz
    have hp_lt : p < z := Nat.lt_of_mem_primesBelow hpz
    have hm_ne_one : m ≠ 1 := by
      rintro rfl
      exact hp_prime.ne_one (Nat.dvd_one.mp hpm)
    have hmf_prime : m.minFac.Prime := Nat.minFac_prime hm_ne_one
    have hmf_dvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hmf_le : m.minFac ≤ p := Nat.minFac_le_of_dvd hp_prime.two_le hpm
    rw [Finset.mem_sdiff, Nat.mem_primesBelow]
    refine ⟨⟨lt_of_le_of_lt hmf_le hp_lt, hmf_prime⟩, fun hmf_z₀ ↦ ?_⟩
    exact hm₀ m.minFac hmf_z₀ hmf_dvd
  have hfib :
      (A₀ \ Az).card =
        ∑ q ∈ z.primesBelow \ z₀.primesBelow,
          ((A₀ \ Az).filter (fun m ↦ m.minFac = q)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hbij :
      ∀ q ∈ z.primesBelow \ z₀.primesBelow,
        ((A₀ \ Az).filter (fun m ↦ m.minFac = q)).card =
          (((A.filter (q ∣ ·)).image (· / q)).filter
            (fun k ↦ ∀ p ∈ q.primesBelow, ¬ p ∣ k)).card := by
    intro q hq
    rw [Finset.mem_sdiff] at hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primesBelow hq.1
    have hq_lt : q < z := Nat.lt_of_mem_primesBelow hq.1
    have hq_ge : z₀ ≤ q := by
      by_contra hlt
      push Not at hlt
      exact hq.2 (Nat.mem_primesBelow.mpr ⟨hlt, hq_prime⟩)
    refine Finset.card_bij (fun m _ ↦ m / q) ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter] at hm
      rcases hm with ⟨⟨⟨hmA, _⟩, _⟩, hmf_eq⟩
      have hqm : q ∣ m := hmf_eq ▸ Nat.minFac_dvd m
      rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨⟨m, Finset.mem_filter.mpr ⟨hmA, hqm⟩, rfl⟩, fun p hp hp_div ↦ ?_⟩
      have hp_prime : p.Prime := Nat.prime_of_mem_primesBelow hp
      have hp_lt : p < q := Nat.lt_of_mem_primesBelow hp
      have hpm : p ∣ m := dvd_trans hp_div (Nat.div_dvd_of_dvd hqm)
      have hmf_le : m.minFac ≤ p := Nat.minFac_le_of_dvd hp_prime.two_le hpm
      omega
    · intro m₁ hm₁ m₂ hm₂ hdiv
      rw [Finset.mem_filter] at hm₁ hm₂
      have hq₁ : q ∣ m₁ := hm₁.2 ▸ Nat.minFac_dvd m₁
      have hq₂ : q ∣ m₂ := hm₂.2 ▸ Nat.minFac_dvd m₂
      rw [← Nat.div_mul_cancel hq₁, hdiv, Nat.div_mul_cancel hq₂]
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_image] at hk
      rcases hk with ⟨⟨m, hm, hmk⟩, hk_rough⟩
      rw [Finset.mem_filter] at hm
      rcases hm with ⟨hmA, hqm⟩
      have hm_pos : 0 < m := hA m hmA
      have hm_ne_one : m ≠ 1 := by
        rintro rfl
        exact hq_prime.ne_one (Nat.dvd_one.mp hqm)
      have hmf_prime : m.minFac.Prime := Nat.minFac_prime hm_ne_one
      have hmf_dvd : m.minFac ∣ m := Nat.minFac_dvd m
      have hmf_le : m.minFac ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hqm
      have hmf_eq : m.minFac = q := by
        by_contra hne
        have hlt : m.minFac < q := lt_of_le_of_ne hmf_le hne
        have hm_eq : m = k * q := hmk ▸ (Nat.div_mul_cancel hqm).symm
        have hmf_mul : m.minFac ∣ k * q := hm_eq ▸ hmf_dvd
        rcases hmf_prime.dvd_mul.mp hmf_mul with hk_dvd | hq_dvd
        · exact hk_rough m.minFac (Nat.mem_primesBelow.mpr ⟨hlt, hmf_prime⟩) hk_dvd
        · have heq := (hq_prime.dvd_iff_eq hmf_prime.ne_one).mp hq_dvd
          exact hne heq.symm
      refine ⟨m, ?_, hmk⟩
      rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨⟨hmA, fun p hp hpm ↦ ?_⟩, fun hAz ↦ ?_⟩, hmf_eq⟩
      · have hp_prime : p.Prime := Nat.prime_of_mem_primesBelow hp
        have hp_lt : p < z₀ := Nat.lt_of_mem_primesBelow hp
        have hmf_le_p : m.minFac ≤ p := Nat.minFac_le_of_dvd hp_prime.two_le hpm
        omega
      · exact hAz.2 q (Nat.mem_primesBelow.mpr ⟨hq_lt, hq_prime⟩) hqm
  have hnat :
      A₀.card =
        Az.card +
          ∑ q ∈ z.primesBelow \ z₀.primesBelow,
            (((A.filter (q ∣ ·)).image (· / q)).filter
              (fun k ↦ ∀ p ∈ q.primesBelow, ¬ p ∣ k)).card := by
    rw [hcard_split, hfib]
    congr 1
    exact Finset.sum_congr rfl hbij
  have hreal :
      (A₀.card : ℝ) =
        (Az.card : ℝ) +
          ∑ q ∈ z.primesBelow \ z₀.primesBelow,
            ((((A.filter (q ∣ ·)).image (· / q)).filter
              (fun k ↦ ∀ p ∈ q.primesBelow, ¬ p ∣ k)).card : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- **A2_01b.4 (Roughness-to-Almost-Prime Ceiling)**:
Any positive integer `m < z ^ (k + 1)` with no prime factor `< z` has `Ω(m) ≤ k`. -/
theorem primeFactorsList_length_le_of_rough_lt_pow {m z k : ℕ}
    (hm : 1 ≤ m) (hrough : ∀ p ∈ z.primesBelow, ¬ p ∣ m) (hlt : m < z ^ (k + 1)) :
    m.primeFactorsList.length ≤ k := by
  have hz_gt_one : 1 < z := by
    by_contra hz
    have hz_le : z ≤ 1 := Nat.le_of_not_lt hz
    interval_cases z
    · simp at hlt
    · simp at hlt
      omega
  have hlist_le : ∀ (L : List ℕ), (∀ p ∈ L, z ≤ p) → z ^ L.length ≤ L.prod := by
    intro L hL
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, List.prod_cons, pow_succ']
      have ha : z ≤ a := hL a (List.mem_cons_self)
      have ht : z ^ t.length ≤ t.prod := ih fun p hp ↦ hL p (List.mem_cons_of_mem a hp)
      exact Nat.mul_le_mul ha ht
  have hmem_ge : ∀ p ∈ m.primeFactorsList, z ≤ p := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactorsList hp
    by_contra hlt_p
    push Not at hlt_p
    exact hrough p (Nat.mem_primesBelow.mpr ⟨hlt_p, hp_prime⟩) hp_dvd
  have hm_ne : m ≠ 0 := by omega
  have hpow_le : z ^ m.primeFactorsList.length ≤ m := by
    calc
      z ^ m.primeFactorsList.length ≤ m.primeFactorsList.prod := hlist_le m.primeFactorsList hmem_ge
      _ = m := Nat.prod_primeFactorsList hm_ne
  have hpow_lt : z ^ m.primeFactorsList.length < z ^ (k + 1) := lt_of_le_of_lt hpow_le hlt
  have hlen_lt : m.primeFactorsList.length < k + 1 :=
    (Nat.pow_lt_pow_iff_right hz_gt_one).mp hpow_lt
  exact Nat.lt_succ_iff.mp hlen_lt

end Andrica
