import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Task `A2_01d` — Rosser–Iwaniec Linear Sieve Combinatorics ($\beta = 2$) & Greedy Well-Factorability

Isolated Neon proof task (`Andrica/Tasks/A2_01d_RosserIwaniecComb.lean`).
Pure finite combinatorics foundation for the Rosser–Iwaniec linear sieve (`A2_01` → `A2_02` `P₄` →
`A2_03` `P₃` → `A2_04` well-factorable `P₂` at level $D = X^{0.588}$).

Definitions (for a descending list of distinct primes `L = [p₁, p₂, ..., p_m]` representing a
squarefree divisor `d = L.prod` with `p₁ > p₂ > ... > p_m`):
- `riDescPrimes d`: the prime factors of `d` sorted in strictly descending order (`d.primeFactors.sort (· ≥ ·)`).
- `riUpperList D L : Prop`: for every `i < L.length`, if `i % 2 = 0` (1-indexed odd position `r = i + 1`),
  then `(L.take i).prod * (L[i]!) ^ 3 < D`.
- `riLowerList D L : Prop`: for every `i < L.length`, if `i % 2 = 1` (1-indexed even position `r = i + 1`),
  then `(L.take i).prod * (L[i]!) ^ 3 < D`.
- `riUpperSet D z`: `(Finset.Icc 1 D).filter (fun d ↦ Squarefree d ∧ (∀ p ∈ d.primeFactors, p < z) ∧ riUpperList D (riDescPrimes d))`.
- `riLowerSet D z`: `(Finset.Icc 1 D).filter (fun d ↦ Squarefree d ∧ (∀ p ∈ d.primeFactors, p < z) ∧ riLowerList D (riDescPrimes d))`.
  *(Wait: for `d ∈ riLowerSet D z` with `z^2 ≤ D` or `d ≤ D`, note `d < D` automatically whenever `L` has length ≥ 2, or length 1 with `p₁ < z ≤ D`, so `d ∈ Icc 1 D` holds automatically for `z ≤ D`!)*

Establishes 4 clean, self-contained combinatorial theorems:
1. `ri_buchstab_sign_inequalities` (`A2_01d.1`, Fundamental Rosser–Iwaniec Sieve Inequalities):
   For any `D z : ℕ` (`1 ≤ D`, `z ≤ D`) and any squarefree `g ≥ 1` with all prime factors `< z`:
   - `(∑ d ∈ g.divisors.filter (fun d ↦ riLowerList D (riDescPrimes d)), (μ d : ℝ)) ≤ if g = 1 then 1 else 0`
   - `(if g = 1 then 1 else 0) ≤ ∑ d ∈ g.divisors.filter (fun d ↦ riUpperList D (riDescPrimes d)), (μ d : ℝ)`
   *(Proof by strong induction on `g` [or `g.primeFactors.card`] via the exact greatest-prime Buchstab identity:
   if `g = 1`, both sums are `μ 1 = 1`; if `g > 1`, let `p` be the maximum prime factor of `g` and `g' = g / p`.
   Splitting `d ∣ g` into `¬ p ∣ d` (`d ∣ g'`) and `p ∣ d` (`d = p * d'`, `d' ∣ g'`, where `μ(p * d') = -μ(d')`
   and `riDescPrimes (p * d') = p :: riDescPrimes d'` shifts parity `i ↦ i + 1` and divides `D` by `p`!
   - For `riUpperList D (p :: L')`: holds iff `p^3 < D` AND `riLowerList (D / p) L'` (careful with integer division: `p * a < D ↔ a < (D + p - 1) / p`, so using real `D : ℝ` avoids floor rounding!).
   LET'S USE `D : ℝ` (`0 < D`)! That makes `p * (L'.take j).prod * (L'[j])^3 < D ↔ (L'.take j).prod * (L'[j])^3 < D / p` AN EXACT EQUIVALENCE WITH ZERO INTEGER-DIVISION ROUNDING!!)*
2. `ri_siftedCount_bounds` (`A2_01d.2`):
   Summing `A2_01d.1` over `m ∈ A` (`g = Nat.gcd m P(z)`) gives for any `A : Finset ℕ` (`∀ m ∈ A, 0 < m`),
   `D : ℝ` (`1 ≤ D`), `z : ℕ` (`(z : ℝ) ≤ D`):
   `∑ d ∈ riLowerSet D z, (μ d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ) ≤ ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)).card : ℝ) ≤ ∑ d ∈ riUpperSet D z, (μ d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)`.
3. `ri_mainSum_buchstab_recursion` (`A2_01d.3` — Exact Buchstab Recursion for `G±(D, z)`):
   Let `riMainUpper (D : ℝ) (z : ℕ) : ℝ := ∑ d ∈ riUpperSet D z, (μ d : ℝ) / (d : ℝ)` and
   `riMainLower (D : ℝ) (z : ℕ) : ℝ := ∑ d ∈ riLowerSet D z, (μ d : ℝ) / (d : ℝ)`.
   For `1 ≤ D` and `2 ≤ z₀ ≤ z` (`(z : ℝ) ≤ D`):
   - `riMainUpper D z = riMainUpper D z₀ - ∑ p ∈ (z.primesBelow \ z₀.primesBelow).filter (fun p ↦ (p : ℝ) ^ 3 < D), (1 / (p : ℝ)) * riMainLower (D / (p : ℝ)) p`
   - `riMainLower D z = riMainLower D z₀ - ∑ p ∈ z.primesBelow \ z₀.primesBelow, (1 / (p : ℝ)) * riMainUpper (D / (p : ℝ)) p`
4. `greedy_well_factorable_of_sq_lt` (`A2_01d.4` — Iwaniec's 2-Line Greedy Well-Factorability Lemma):
   For any descending list of positive reals `L : List ℝ` (`L.Pairwise (· ≥ ·)` and `∀ x ∈ L, 1 ≤ x`) and `D : ℝ` (`0 < D`):
   if `∀ i (hi : i < L.length), (L.take i).prod * (L[i]'hi) ^ 2 < D`,
   then for EVERY `M₀ R₀ : ℝ` with `1 ≤ M₀`, `1 ≤ R₀`, `M₀ * R₀ = D`, there exists a boolean partition
   `mask : List Bool` (`mask.length = L.length`) splitting `L` into `A` and `B` with `A.prod ≤ M₀`, `B.prod ≤ R₀`, and `A.prod * B.prod = L.prod`!
   *(Also note the immediate corollary: both `riUpperList D L` and `(∀ x ∈ L, x ^ 2 < D) ∧ riLowerList D L` imply `(L.take i).prod * L[i]^2 < D` for ALL `i < L.length`, proved right alongside as `ri_implies_sq_lt`!)*

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Finset ArithmeticFunction

/-- Prime factors of `d` sorted in descending order `p₁ > p₂ > ... > p_m`. -/
def riDescPrimes (d : ℕ) : List ℕ :=
  d.primeFactors.sort (· ≥ ·)

/-- Rosser–Iwaniec `β = 2` upper-sieve condition on a descending prime list:
at every 0-indexed even position `i` (1-indexed odd `r = i + 1`), `(∏_{j < i} p_j) * p_i^3 < D`. -/
def riUpperList (D : ℝ) (L : List ℕ) : Prop :=
  ∀ i : ℕ, (hi : i < L.length) → i % 2 = 0 →
    (((L.take i).prod : ℕ) : ℝ) * ((L[i]'hi : ℕ) : ℝ) ^ 3 < D

/-- Rosser–Iwaniec `β = 2` lower-sieve condition on a descending prime list:
at every 0-indexed odd position `i` (1-indexed even `r = i + 1`), `(∏_{j < i} p_j) * p_i^3 < D`. -/
def riLowerList (D : ℝ) (L : List ℕ) : Prop :=
  ∀ i : ℕ, (hi : i < L.length) → i % 2 = 1 →
    (((L.take i).prod : ℕ) : ℝ) * ((L[i]'hi : ℕ) : ℝ) ^ 3 < D

/-- Upper-sieve support set `𝒟⁺(D, z)` of squarefree `z`-smooth divisors `d` satisfying `riUpperList D`. -/
noncomputable def riUpperSet (D : ℝ) (z : ℕ) : Finset ℕ :=
  letI := Classical.decPred (fun d : ℕ ↦ riUpperList D (riDescPrimes d))
  (Finset.Icc 1 ⌊D⌋₊).filter (fun d ↦ Squarefree d ∧ (∀ p ∈ d.primeFactors, p < z) ∧
    riUpperList D (riDescPrimes d))

/-- Lower-sieve support set `𝒟⁻(D, z)` of squarefree `z`-smooth divisors `d` satisfying `riLowerList D`. -/
noncomputable def riLowerSet (D : ℝ) (z : ℕ) : Finset ℕ :=
  letI := Classical.decPred (fun d : ℕ ↦ riLowerList D (riDescPrimes d))
  (Finset.Icc 1 ⌊D⌋₊).filter (fun d ↦ Squarefree d ∧ (∀ p ∈ d.primeFactors, p < z) ∧
    riLowerList D (riDescPrimes d))

/-- Rosser–Iwaniec upper-sieve main term `G⁺(D, z) = ∑_{d ∈ 𝒟⁺(D, z)} μ(d) / d`. -/
noncomputable def riMainUpper (D : ℝ) (z : ℕ) : ℝ :=
  ∑ d ∈ riUpperSet D z, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)

/-- Rosser–Iwaniec lower-sieve main term `G⁻(D, z) = ∑_{d ∈ 𝒟⁻(D, z)} μ(d) / d`. -/
noncomputable def riMainLower (D : ℝ) (z : ℕ) : ℝ :=
  ∑ d ∈ riLowerSet D z, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)

/-! ### Internal Helpers for `riDescPrimes`, `riUpperList`, `riLowerList` -/

private lemma riDescPrimes_one : riDescPrimes 1 = [] := by
  simp [riDescPrimes]

private lemma mem_riDescPrimes {d p : ℕ} : p ∈ riDescPrimes d ↔ p ∈ d.primeFactors := by
  simp [riDescPrimes]

private lemma riDescPrimes_pairwise (d : ℕ) : (riDescPrimes d).Pairwise (· ≥ ·) :=
  Finset.pairwise_sort _ _

private lemma riDescPrimes_prod_eq {d : ℕ} (hd : Squarefree d) : (riDescPrimes d).prod = d := by
  rw [← Multiset.prod_coe, riDescPrimes, Finset.sort_eq]
  have h := Nat.prod_primeFactors_of_squarefree hd
  rwa [Finset.prod_eq_multiset_prod, Multiset.map_id'] at h

private lemma riDescPrimes_cons {p d' : ℕ} (hp : p.Prime) (hd' : Squarefree d')
    (hmax : ∀ q ∈ d'.primeFactors, q < p) :
    riDescPrimes (p * d') = p :: riDescPrimes d' := by
  have hp_not : p ∉ d'.primeFactors := fun h ↦ lt_irrefl p (hmax p h)
  have hpf : (p * d').primeFactors = Finset.cons p d'.primeFactors hp_not := by
    rw [Nat.primeFactors_mul hp.ne_zero hd'.ne_zero, hp.primeFactors,
      Finset.singleton_union, Finset.cons_eq_insert]
  rw [riDescPrimes, hpf]
  exact Finset.sort_cons (· ≥ ·) (fun q hq ↦ (hmax q hq).le) hp_not

private lemma list_prod_take_succ_nat {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    (L.take (i + 1)).prod = (L.take i).prod * L[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.prod_append, List.prod_singleton]

private lemma riUpperList_nil (D : ℝ) : riUpperList D [] :=
  fun _ hi _ ↦ absurd hi (by simp)

private lemma riLowerList_nil (D : ℝ) : riLowerList D [] :=
  fun _ hi _ ↦ absurd hi (by simp)

private lemma riUpperList_cons {D : ℝ} {p : ℕ} (hp : 0 < (p : ℝ)) {L' : List ℕ} :
    riUpperList D (p :: L') ↔ (p : ℝ) ^ 3 < D ∧ riLowerList (D / (p : ℝ)) L' := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0 (by simp) rfl
      simpa using h0
    · intro j hj hmod
      have hj' := h (j + 1) (by simpa using hj) (by omega)
      simp only [List.take_succ_cons, List.prod_cons, List.getElem_cons_succ,
        Nat.cast_mul] at hj'
      rw [lt_div_iff₀ hp]
      linarith
  · rintro ⟨hp3, hL'⟩ i hi hmod
    rcases i with _ | j
    · simpa using hp3
    · have hj : j < L'.length := by simpa using hi
      have hmod' : j % 2 = 1 := by omega
      have hj' := hL' j hj hmod'
      rw [lt_div_iff₀ hp] at hj'
      simp only [List.take_succ_cons, List.prod_cons, List.getElem_cons_succ, Nat.cast_mul]
      linarith

private lemma riLowerList_cons {D : ℝ} {p : ℕ} (hp : 0 < (p : ℝ)) {L' : List ℕ} :
    riLowerList D (p :: L') ↔ riUpperList (D / (p : ℝ)) L' := by
  constructor
  · intro h j hj hmod
    have hj' := h (j + 1) (by simpa using hj) (by omega)
    simp only [List.take_succ_cons, List.prod_cons, List.getElem_cons_succ, Nat.cast_mul] at hj'
    rw [lt_div_iff₀ hp]
    linarith
  · intro hL' i hi hmod
    rcases i with _ | j
    · omega
    · have hj : j < L'.length := by simpa using hi
      have hmod' : j % 2 = 0 := by omega
      have hj' := hL' j hj hmod'
      rw [lt_div_iff₀ hp] at hj'
      simp only [List.take_succ_cons, List.prod_cons, List.getElem_cons_succ, Nat.cast_mul]
      linarith

private lemma riUpperList_prod_lt {D : ℝ} {L : List ℕ}
    (hpair : L.Pairwise (· ≥ ·)) (hge : ∀ x ∈ L, 2 ≤ x)
    (hL : riUpperList D L) (hne : L ≠ []) : (L.prod : ℝ) < D := by
  have hm_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  by_cases hodd : L.length % 2 = 1
  · set i := L.length - 1
    have hi : i < L.length := by omega
    have hprod : L.prod = (L.take i).prod * L[i] := by
      have h1 : i + 1 = L.length := by omega
      calc L.prod = (L.take L.length).prod := by rw [List.take_of_length_le (le_refl L.length)]
        _ = (L.take (i + 1)).prod := by rw [h1]
        _ = (L.take i).prod * L[i] := list_prod_take_succ_nat hi
    have hcond := hL i hi (by omega)
    have hge_i : (2 : ℝ) ≤ (L[i] : ℝ) := by exact_mod_cast hge L[i] (List.getElem_mem hi)
    have hpow2 : (L[i] : ℝ) ≤ (L[i] : ℝ) * (L[i] : ℝ) := by nlinarith
    have hpow : (L[i] : ℝ) ≤ (L[i] : ℝ) ^ 3 := by nlinarith
    have htake_nonneg : (0 : ℝ) ≤ ((L.take i).prod : ℕ) := Nat.cast_nonneg _
    rw [hprod, Nat.cast_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow htake_nonneg) hcond
  · have hm2 : 2 ≤ L.length := by omega
    set i := L.length - 2
    have hi : i < L.length := by omega
    have hi1 : i + 1 < L.length := by omega
    have hprod : L.prod = (L.take i).prod * L[i] * L[i + 1] := by
      have h1 : i + 2 = L.length := by omega
      calc L.prod = (L.take L.length).prod := by rw [List.take_of_length_le (le_refl L.length)]
        _ = (L.take (i + 2)).prod := by rw [h1]
        _ = (L.take (i + 1)).prod * L[i + 1] := list_prod_take_succ_nat hi1
        _ = (L.take i).prod * L[i] * L[i + 1] := by rw [list_prod_take_succ_nat hi]
    have hcond := hL i hi (by omega)
    have hle : (L[i + 1] : ℝ) ≤ (L[i] : ℝ) := by
      exact_mod_cast (List.pairwise_iff_getElem.mp hpair) i (i + 1) hi hi1 (by omega)
    have hge_i : (2 : ℝ) ≤ (L[i] : ℝ) := by exact_mod_cast hge L[i] (List.getElem_mem hi)
    have hge_i1 : (0 : ℝ) ≤ (L[i + 1] : ℝ) := Nat.cast_nonneg _
    have hpow2 : (L[i] : ℝ) * (L[i + 1] : ℝ) ≤ (L[i] : ℝ) * (L[i] : ℝ) := by nlinarith
    have hpow : (L[i] : ℝ) * (L[i + 1] : ℝ) ≤ (L[i] : ℝ) ^ 3 := by nlinarith
    have htake_nonneg : (0 : ℝ) ≤ ((L.take i).prod : ℕ) := Nat.cast_nonneg _
    rw [hprod, Nat.cast_mul, Nat.cast_mul, mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow htake_nonneg) hcond

private lemma riLowerList_prod_lt {D : ℝ} {z : ℕ} (hzD : (z : ℝ) ≤ D) {L : List ℕ}
    (hpair : L.Pairwise (· ≥ ·)) (hge : ∀ x ∈ L, 2 ≤ x) (hlt : ∀ x ∈ L, x < z)
    (hL : riLowerList D L) (hne : L ≠ []) : (L.prod : ℝ) < D := by
  have hm_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  by_cases hm1 : L.length = 1
  · have hprod : L.prod = L[0] := by
      calc L.prod = (L.take L.length).prod := by rw [List.take_of_length_le (le_refl L.length)]
        _ = (L.take 1).prod := by rw [hm1]
        _ = (L.take 0).prod * L[0] := list_prod_take_succ_nat (by omega)
        _ = L[0] := by simp
    have h0 : L[0] < z := hlt L[0] (List.getElem_mem (by omega))
    have h0' : (L[0] : ℝ) < (z : ℝ) := Nat.cast_lt.mpr h0
    rw [hprod]
    linarith
  · have hm2 : 2 ≤ L.length := by omega
    by_cases heven : L.length % 2 = 0
    · set i := L.length - 1
      have hi : i < L.length := by omega
      have hprod : L.prod = (L.take i).prod * L[i] := by
        have h1 : i + 1 = L.length := by omega
        calc L.prod = (L.take L.length).prod := by rw [List.take_of_length_le (le_refl L.length)]
          _ = (L.take (i + 1)).prod := by rw [h1]
          _ = (L.take i).prod * L[i] := list_prod_take_succ_nat hi
      have hcond := hL i hi (by omega)
      have hge_i : (2 : ℝ) ≤ (L[i] : ℝ) := by exact_mod_cast hge L[i] (List.getElem_mem hi)
      have hpow2 : (L[i] : ℝ) ≤ (L[i] : ℝ) * (L[i] : ℝ) := by nlinarith
      have hpow : (L[i] : ℝ) ≤ (L[i] : ℝ) ^ 3 := by nlinarith
      have htake_nonneg : (0 : ℝ) ≤ ((L.take i).prod : ℕ) := Nat.cast_nonneg _
      rw [hprod, Nat.cast_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow htake_nonneg) hcond
    · have hm3 : 3 ≤ L.length := by omega
      set i := L.length - 2
      have hi : i < L.length := by omega
      have hi1 : i + 1 < L.length := by omega
      have hprod : L.prod = (L.take i).prod * L[i] * L[i + 1] := by
        have h1 : i + 2 = L.length := by omega
        calc L.prod = (L.take L.length).prod := by rw [List.take_of_length_le (le_refl L.length)]
          _ = (L.take (i + 2)).prod := by rw [h1]
          _ = (L.take (i + 1)).prod * L[i + 1] := list_prod_take_succ_nat hi1
          _ = (L.take i).prod * L[i] * L[i + 1] := by rw [list_prod_take_succ_nat hi]
      have hcond := hL i hi (by omega)
      have hle : (L[i + 1] : ℝ) ≤ (L[i] : ℝ) := by
        exact_mod_cast (List.pairwise_iff_getElem.mp hpair) i (i + 1) hi hi1 (by omega)
      have hge_i : (2 : ℝ) ≤ (L[i] : ℝ) := by exact_mod_cast hge L[i] (List.getElem_mem hi)
      have hge_i1 : (0 : ℝ) ≤ (L[i + 1] : ℝ) := Nat.cast_nonneg _
      have hpow2 : (L[i] : ℝ) * (L[i + 1] : ℝ) ≤ (L[i] : ℝ) * (L[i] : ℝ) := by nlinarith
      have hpow : (L[i] : ℝ) * (L[i + 1] : ℝ) ≤ (L[i] : ℝ) ^ 3 := by nlinarith
      have htake_nonneg : (0 : ℝ) ≤ ((L.take i).prod : ℕ) := Nat.cast_nonneg _
      rw [hprod, Nat.cast_mul, Nat.cast_mul, mul_assoc]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow htake_nonneg) hcond

private lemma riUpperSet_mem_iff {D : ℝ} (hD : 1 ≤ D) {z d : ℕ} :
    d ∈ riUpperSet D z ↔
      Squarefree d ∧ (∀ p ∈ d.primeFactors, p < z) ∧ riUpperList D (riDescPrimes d) := by
  simp only [riUpperSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hsq, hsm, hup⟩ ↦ ⟨⟨Nat.pos_of_ne_zero hsq.ne_zero, ?_⟩, hsq, hsm, hup⟩⟩
  apply Nat.le_floor
  by_cases hd1 : d = 1
  · simpa [hd1] using hD
  · have hne : riDescPrimes d ≠ [] := by
      intro hem
      have h1 : d = 1 := by simpa [hem] using (riDescPrimes_prod_eq hsq).symm
      exact hd1 h1
    have hge : ∀ x ∈ riDescPrimes d, 2 ≤ x := fun x hx ↦
      (Nat.prime_of_mem_primeFactors (mem_riDescPrimes.mp hx)).two_le
    have hlt := riUpperList_prod_lt (riDescPrimes_pairwise d) hge hup hne
    rw [riDescPrimes_prod_eq hsq] at hlt
    exact hlt.le

private lemma riLowerSet_mem_iff {D : ℝ} (hD : 1 ≤ D) {z d : ℕ} (hzD : (z : ℝ) ≤ D) :
    d ∈ riLowerSet D z ↔
      Squarefree d ∧ (∀ p ∈ d.primeFactors, p < z) ∧ riLowerList D (riDescPrimes d) := by
  simp only [riLowerSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hsq, hsm, hlo⟩ ↦ ⟨⟨Nat.pos_of_ne_zero hsq.ne_zero, ?_⟩, hsq, hsm, hlo⟩⟩
  apply Nat.le_floor
  by_cases hd1 : d = 1
  · simpa [hd1] using hD
  · have hne : riDescPrimes d ≠ [] := by
      intro hem
      have h1 : d = 1 := by simpa [hem] using (riDescPrimes_prod_eq hsq).symm
      exact hd1 h1
    have hge : ∀ x ∈ riDescPrimes d, 2 ≤ x := fun x hx ↦
      (Nat.prime_of_mem_primeFactors (mem_riDescPrimes.mp hx)).two_le
    have hlt' : ∀ x ∈ riDescPrimes d, x < z := fun x hx ↦ hsm x (mem_riDescPrimes.mp hx)
    have hlt := riLowerList_prod_lt hzD (riDescPrimes_pairwise d) hge hlt' hlo hne
    rw [riDescPrimes_prod_eq hsq] at hlt
    exact hlt.le

private lemma divisors_split_maxPrime {g p g' : ℕ} (hg : Squarefree g)
    (hp : p.Prime) (hg_eq : g = p * g') (hp_not : ¬ p ∣ g') :
    g.divisors = g'.divisors ∪ g'.divisors.image (p * ·) ∧
      Disjoint g'.divisors (g'.divisors.image (p * ·)) := by
  have hg_ne : g ≠ 0 := hg.ne_zero
  have hg'_ne : g' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hg_eq; exact hg_ne hg_eq
  constructor
  · ext d
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hd, -⟩
      by_cases hpd : p ∣ d
      · right
        obtain ⟨d', rfl⟩ := hpd
        refine ⟨d', ⟨?_, hg'_ne⟩, rfl⟩
        rw [hg_eq] at hd
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
      · left
        refine ⟨?_, hg'_ne⟩
        rw [hg_eq] at hd
        exact (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd
    · rintro (⟨hd, -⟩ | ⟨d', ⟨hd', -⟩, rfl⟩)
      · exact ⟨hd.trans (by rw [hg_eq]; exact dvd_mul_left g' p), hg_ne⟩
      · exact ⟨by rw [hg_eq]; exact mul_dvd_mul_left p hd', hg_ne⟩
  · rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [Nat.mem_divisors, Finset.mem_image] at hd1 hd2
    obtain ⟨d', -, rfl⟩ := hd2
    exact hp_not (dvd_trans (dvd_mul_right p d') hd1.1)

private lemma moebius_mul_prime_of_not_dvd {p d' : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ d') :
    ArithmeticFunction.moebius (p * d') = - ArithmeticFunction.moebius d' := by
  have hcop : Nat.Coprime p d' := hp.coprime_iff_not_dvd.mpr hndvd
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    ArithmeticFunction.moebius_apply_prime hp]
  ring

open Classical in
private lemma ri_buchstab_sign_inequalities_aux :
    ∀ (k : ℕ) {D : ℝ}, 0 < D → ∀ {g : ℕ}, Squarefree g → g.primeFactors.card ≤ k →
      (∑ d ∈ g.divisors.filter (fun d ↦ riLowerList D (riDescPrimes d)),
          (ArithmeticFunction.moebius d : ℝ)) ≤ (if g = 1 then (1 : ℝ) else 0) ∧
      (if g = 1 then (1 : ℝ) else 0) ≤
        (∑ d ∈ g.divisors.filter (fun d ↦ riUpperList D (riDescPrimes d)),
          (ArithmeticFunction.moebius d : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro D hD g hg hk
    have hcard : g.primeFactors.card = 0 := Nat.le_zero.mp hk
    have hg1 : g = 1 := by
      rw [← Nat.prod_primeFactors_of_squarefree hg, Finset.card_eq_zero.mp hcard, Finset.prod_empty]
    subst hg1
    have hlow : (Finset.filter (fun d ↦ riLowerList D (riDescPrimes d)) (Nat.divisors 1)) = {1} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_one, ne_eq, one_ne_zero,
        not_false_eq_true, and_true, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, riDescPrimes_one]; exact riLowerList_nil D⟩⟩
    have hup : (Finset.filter (fun d ↦ riUpperList D (riDescPrimes d)) (Nat.divisors 1)) = {1} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_one, ne_eq, one_ne_zero,
        not_false_eq_true, and_true, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, riDescPrimes_one]; exact riUpperList_nil D⟩⟩
    rw [hlow, hup]
    simp
  | succ k ih =>
    intro D hD g hg hk
    by_cases hg1 : g = 1
    · subst hg1
      have hlow : (Finset.filter (fun d ↦ riLowerList D (riDescPrimes d)) (Nat.divisors 1)) = {1} := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_one, ne_eq, one_ne_zero,
          not_false_eq_true, and_true, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, riDescPrimes_one]; exact riLowerList_nil D⟩⟩
      have hup : (Finset.filter (fun d ↦ riUpperList D (riDescPrimes d)) (Nat.divisors 1)) = {1} := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_one, ne_eq, one_ne_zero,
          not_false_eq_true, and_true, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, riDescPrimes_one]; exact riUpperList_nil D⟩⟩
      rw [hlow, hup]
      simp
    · have hne : g.primeFactors.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hem
        apply hg1
        rw [← Nat.prod_primeFactors_of_squarefree hg, hem, Finset.prod_empty]
      set p := g.primeFactors.max' hne
      have hp_mem : p ∈ g.primeFactors := Finset.max'_mem g.primeFactors hne
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_dvd : p ∣ g := Nat.dvd_of_mem_primeFactors hp_mem
      set g' := g / p
      have hg_eq : g = p * g' := (Nat.mul_div_cancel' hp_dvd).symm
      have hg' : Squarefree g' := by
        rw [hg_eq] at hg; exact hg.of_mul_right
      have hcop : Nat.Coprime p g' := by
        rw [hg_eq] at hg; exact Nat.coprime_of_squarefree_mul hg
      have hp_not_dvd : ¬ p ∣ g' := by
        intro h; exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl h)
      have hp_not_mem : p ∉ g'.primeFactors :=
        fun h ↦ hp_not_dvd (Nat.dvd_of_mem_primeFactors h)
      have hpf : g.primeFactors = insert p g'.primeFactors := by
        rw [hg_eq, Nat.primeFactors_mul hp.ne_zero hg'.ne_zero, hp.primeFactors,
          Finset.singleton_union]
      have hk' : g'.primeFactors.card ≤ k := by
        rw [hpf, Finset.card_insert_of_notMem hp_not_mem] at hk
        omega
      have hmax : ∀ q ∈ g'.primeFactors, q < p := by
        intro q hq
        have hq_mem : q ∈ g.primeFactors := by rw [hpf]; exact Finset.mem_insert_of_mem hq
        have hle : q ≤ p := Finset.le_max' g.primeFactors q hq_mem
        have hne_q : q ≠ p := fun heq ↦ hp_not_mem (heq ▸ hq)
        exact lt_of_le_of_ne hle hne_q
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have hDp_pos : 0 < D / (p : ℝ) := div_pos hD hp_pos
      obtain ⟨hlow_g', hup_g'⟩ := ih hD hg' hk'
      obtain ⟨hlow_Dp, hup_Dp⟩ := ih hDp_pos hg' hk'
      obtain ⟨hdiv_eq, hdiv_disj⟩ := divisors_split_maxPrime hg hp hg_eq hp_not_dvd
      have h_mul_inj : Set.InjOn (p * ·) (g'.divisors : Set ℕ) :=
        fun a _ b _ hab ↦ mul_left_cancel₀ hp.ne_zero hab
      have h_sub_prop : ∀ d' ∈ g'.divisors,
          Squarefree d' ∧ ¬ p ∣ d' ∧ riDescPrimes (p * d') = p :: riDescPrimes d' := by
        intro d' hd'
        have hd'_dvd : d' ∣ g' := (Nat.mem_divisors.mp hd').1
        have hd'_sq : Squarefree d' := hg'.squarefree_of_dvd hd'_dvd
        have hd'_ndvd : ¬ p ∣ d' := fun h ↦ hp_not_dvd (h.trans hd'_dvd)
        have hd'_max : ∀ q ∈ d'.primeFactors, q < p := fun q hq ↦
          hmax q (Nat.primeFactors_mono hd'_dvd hg'.ne_zero hq)
        exact ⟨hd'_sq, hd'_ndvd, riDescPrimes_cons hp hd'_sq hd'_max⟩
      -- Lower inequality
      have h_low_eq :
          (∑ d ∈ g.divisors.filter (fun d ↦ riLowerList D (riDescPrimes d)),
              (ArithmeticFunction.moebius d : ℝ)) =
            (∑ d ∈ g'.divisors.filter (fun d ↦ riLowerList D (riDescPrimes d)),
              (ArithmeticFunction.moebius d : ℝ)) -
            (∑ d' ∈ g'.divisors.filter (fun d' ↦ riUpperList (D / (p : ℝ)) (riDescPrimes d')),
              (ArithmeticFunction.moebius d' : ℝ)) := by
        have hf_split :
            g.divisors.filter (fun d ↦ riLowerList D (riDescPrimes d)) =
              g'.divisors.filter (fun d ↦ riLowerList D (riDescPrimes d)) ∪
              (g'.divisors.filter (fun d' ↦ riUpperList (D / (p : ℝ)) (riDescPrimes d'))).image (p * ·) := by
          rw [hdiv_eq, Finset.filter_union]
          congr 1
          ext d
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨d', hd', rfl⟩, hlo⟩
            refine ⟨d', ⟨hd', ?_⟩, rfl⟩
            obtain ⟨_, _, hdesc⟩ := h_sub_prop d' hd'
            rw [hdesc, riLowerList_cons hp_pos] at hlo
            exact hlo
          · rintro ⟨d', ⟨hd', hup'⟩, rfl⟩
            refine ⟨⟨d', hd', rfl⟩, ?_⟩
            obtain ⟨_, _, hdesc⟩ := h_sub_prop d' hd'
            rw [hdesc, riLowerList_cons hp_pos]
            exact hup'
        have hdisj' : Disjoint
            (g'.divisors.filter (fun d ↦ riLowerList D (riDescPrimes d)))
            ((g'.divisors.filter (fun d' ↦ riUpperList (D / (p : ℝ)) (riDescPrimes d'))).image (p * ·)) := by
          refine Finset.disjoint_left.mpr fun d hd1 hd2 ↦ ?_
          rw [Finset.mem_filter] at hd1
          rw [Finset.mem_image] at hd2
          obtain ⟨d', hd'_mem, hd_eq'⟩ := hd2
          rw [Finset.mem_filter] at hd'_mem
          rw [← hd_eq'] at hd1
          exact (Finset.disjoint_left.mp hdiv_disj) hd1.1 (Finset.mem_image_of_mem _ hd'_mem.1)
        rw [hf_split, Finset.sum_union hdisj', Finset.sum_image]
        · rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun d' hd' ↦ ?_
          rw [Finset.mem_filter] at hd'
          obtain ⟨_, hd'_ndvd, _⟩ := h_sub_prop d' hd'.1
          simp [moebius_mul_prime_of_not_dvd hp hd'_ndvd]
        · intro a ha b hb hab
          exact mul_left_cancel₀ hp.ne_zero hab
      -- Upper inequality
      have h_up_eq :
          (∑ d ∈ g.divisors.filter (fun d ↦ riUpperList D (riDescPrimes d)),
              (ArithmeticFunction.moebius d : ℝ)) =
            (∑ d ∈ g'.divisors.filter (fun d ↦ riUpperList D (riDescPrimes d)),
              (ArithmeticFunction.moebius d : ℝ)) -
            (if (p : ℝ) ^ 3 < D then
              ∑ d' ∈ g'.divisors.filter (fun d' ↦ riLowerList (D / (p : ℝ)) (riDescPrimes d')),
                (ArithmeticFunction.moebius d' : ℝ)
            else 0) := by
        by_cases hp3 : (p : ℝ) ^ 3 < D
        · rw [ite_eq_left hp3]
          have hf_split :
              g.divisors.filter (fun d ↦ riUpperList D (riDescPrimes d)) =
                g'.divisors.filter (fun d ↦ riUpperList D (riDescPrimes d)) ∪
                (g'.divisors.filter (fun d' ↦ riLowerList (D / (p : ℝ)) (riDescPrimes d'))).image (p * ·) := by
            rw [hdiv_eq, Finset.filter_union]
            congr 1
            ext d
            simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨d', hd', rfl⟩, hup⟩
              refine ⟨d', ⟨hd', ?_⟩, rfl⟩
              obtain ⟨_, _, hdesc⟩ := h_sub_prop d' hd'
              rw [hdesc, riUpperList_cons hp_pos] at hup
              exact hup.2
            · rintro ⟨d', ⟨hd', hlo'⟩, rfl⟩
              refine ⟨⟨d', hd', rfl⟩, ?_⟩
              obtain ⟨_, _, hdesc⟩ := h_sub_prop d' hd'
              rw [hdesc, riUpperList_cons hp_pos]
              exact ⟨hp3, hlo'⟩
          have hdisj' : Disjoint
              (g'.divisors.filter (fun d ↦ riUpperList D (riDescPrimes d)))
              ((g'.divisors.filter (fun d' ↦ riLowerList (D / (p : ℝ)) (riDescPrimes d'))).image (p * ·)) := by
            refine Finset.disjoint_left.mpr fun d hd1 hd2 ↦ ?_
            rw [Finset.mem_filter] at hd1
            rw [Finset.mem_image] at hd2
            obtain ⟨d', hd'_mem, hd_eq'⟩ := hd2
            rw [Finset.mem_filter] at hd'_mem
            rw [← hd_eq'] at hd1
            exact (Finset.disjoint_left.mp hdiv_disj) hd1.1 (Finset.mem_image_of_mem _ hd'_mem.1)
          rw [hf_split, Finset.sum_union hdisj', Finset.sum_image]
          · rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
            congr 1
            refine Finset.sum_congr rfl fun d' hd' ↦ ?_
            rw [Finset.mem_filter] at hd'
            obtain ⟨_, hd'_ndvd, _⟩ := h_sub_prop d' hd'.1
            simp [moebius_mul_prime_of_not_dvd hp hd'_ndvd]
          · intro a ha b hb hab
            exact mul_left_cancel₀ hp.ne_zero hab
        · simp only [hp3, ↓reduceIte, sub_zero]
          congr 1
          rw [hdiv_eq, Finset.filter_union]
          have hempty : (g'.divisors.image (p * ·)).filter (fun d ↦ riUpperList D (riDescPrimes d)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro d hd hup
            rw [Finset.mem_image] at hd
            obtain ⟨d', hd', rfl⟩ := hd
            obtain ⟨_, _, hdesc⟩ := h_sub_prop d' hd'
            rw [hdesc, riUpperList_cons hp_pos] at hup
            exact hp3 hup.1
          rw [hempty, Finset.union_empty]
      simp only [hg1, ↓reduceIte, h_low_eq, h_up_eq]
      by_cases hg'1 : g' = 1
      · simp only [hg'1, ↓reduceIte] at hlow_g' hup_g' hlow_Dp hup_Dp ⊢
        constructor
        · linarith
        · split_ifs <;> linarith
      · simp only [hg'1, ↓reduceIte] at hlow_g' hup_g' hlow_Dp hup_Dp ⊢
        constructor
        · linarith
        · split_ifs <;> linarith

/-- **A2_01d.1 (Fundamental Rosser–Iwaniec `β = 2` Sign Inequalities)**:
For `1 ≤ D`, `z : ℕ` with `(z : ℝ) ≤ D`, and any squarefree `g` whose prime factors are `< z`,
the lower-sieve Möbius sum over `d ∣ g` is `≤ 1_{g = 1}` and the upper-sieve sum is `≥ 1_{g = 1}`. -/
theorem ri_buchstab_sign_inequalities {D : ℝ} (hD : 1 ≤ D) {z g : ℕ}
    (hzD : (z : ℝ) ≤ D) (hg : Squarefree g) (hg_smooth : ∀ p ∈ g.primeFactors, p < z) :
    (∑ d ∈ (riLowerSet D z).filter (· ∣ g), (ArithmeticFunction.moebius d : ℝ)) ≤
        (if g = 1 then (1 : ℝ) else 0) ∧
    (if g = 1 then (1 : ℝ) else 0) ≤
        (∑ d ∈ (riUpperSet D z).filter (· ∣ g), (ArithmeticFunction.moebius d : ℝ)) := by
  classical
  have hlow_eq :
      (riLowerSet D z).filter (· ∣ g) =
        g.divisors.filter (fun d ↦ riLowerList D (riDescPrimes d)) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, riLowerSet_mem_iff hD hzD]
    constructor
    · rintro ⟨⟨_, _, hlo⟩, hdvd⟩
      exact ⟨⟨hdvd, hg.ne_zero⟩, hlo⟩
    · rintro ⟨⟨hdvd, _⟩, hlo⟩
      refine ⟨⟨hg.squarefree_of_dvd hdvd, ?_, hlo⟩, hdvd⟩
      intro p hp
      exact hg_smooth p (Nat.primeFactors_mono hdvd hg.ne_zero hp)
  have hup_eq :
      (riUpperSet D z).filter (· ∣ g) =
        g.divisors.filter (fun d ↦ riUpperList D (riDescPrimes d)) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, riUpperSet_mem_iff hD]
    constructor
    · rintro ⟨⟨_, _, hup⟩, hdvd⟩
      exact ⟨⟨hdvd, hg.ne_zero⟩, hup⟩
    · rintro ⟨⟨hdvd, _⟩, hup⟩
      refine ⟨⟨hg.squarefree_of_dvd hdvd, ?_, hup⟩, hdvd⟩
      intro p hp
      exact hg_smooth p (Nat.primeFactors_mono hdvd hg.ne_zero hp)
  rw [hlow_eq, hup_eq]
  exact ri_buchstab_sign_inequalities_aux g.primeFactors.card (lt_of_lt_of_le zero_lt_one hD) hg le_rfl

/-- **A2_01d.2 (Combinatorial Rosser–Iwaniec Linear Sieve Bounds on Finite Sets)**:
For any `A : Finset ℕ` of positive integers, `1 ≤ D`, and `(z : ℝ) ≤ D`, the sifted count
`#{m ∈ A | ∀ p < z, ¬ p ∣ m}` is sandwiched between the lower and upper Rosser–Iwaniec divisor sums. -/
theorem ri_siftedCount_bounds (A : Finset ℕ) (hA : ∀ m ∈ A, 0 < m)
    {D : ℝ} (hD : 1 ≤ D) {z : ℕ} (hzD : (z : ℝ) ≤ D) :
    (∑ d ∈ riLowerSet D z,
        (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)) ≤
      ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)).card : ℝ) ∧
    ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)).card : ℝ) ≤
      (∑ d ∈ riUpperSet D z,
        (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)) := by
  set P := ∏ p ∈ z.primesBelow, p
  have hP_prime : ∀ p ∈ z.primesBelow, p.Prime := fun p hp ↦ (Nat.mem_primesBelow.mp hp).2
  have hP_pf : P.primeFactors = z.primesBelow := Nat.primeFactors_prod hP_prime
  have hP_sq : Squarefree P := by
    have h := Nat.squarefree_prod_primeFactors P
    rwa [hP_pf] at h
  have hP_pos : 0 < P := Nat.pos_of_ne_zero hP_sq.ne_zero
  have hd_dvd_P_of_low : ∀ d ∈ riLowerSet D z, d ∣ P := by
    intro d hd
    rw [riLowerSet_mem_iff hD hzD] at hd
    rw [← Nat.prod_primeFactors_of_squarefree hd.1]
    exact Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦
      Nat.mem_primesBelow.mpr ⟨hd.2.1 p hp, Nat.prime_of_mem_primeFactors hp⟩
  have hd_dvd_P_of_up : ∀ d ∈ riUpperSet D z, d ∣ P := by
    intro d hd
    rw [riUpperSet_mem_iff hD] at hd
    rw [← Nat.prod_primeFactors_of_squarefree hd.1]
    exact Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦
      Nat.mem_primesBelow.mpr ⟨hd.2.1 p hp, Nat.prime_of_mem_primeFactors hp⟩
  have hg_iff : ∀ m ∈ A, (∀ p ∈ z.primesBelow, ¬ p ∣ m) ↔ Nat.gcd m P = 1 := by
    intro m hm
    constructor
    · intro h
      by_contra hne
      have hg_pos : 0 < Nat.gcd m P := Nat.gcd_pos_of_pos_left P (hA m hm)
      set q := (Nat.gcd m P).minFac
      have hq : q.Prime := Nat.minFac_prime hne
      have hqd : q ∣ Nat.gcd m P := Nat.minFac_dvd _
      have hqm : q ∣ m := hqd.trans (Nat.gcd_dvd_left m P)
      have hqP : q ∣ P := hqd.trans (Nat.gcd_dvd_right m P)
      have hq_mem : q ∈ z.primesBelow := by
        rw [← hP_pf]
        exact Nat.mem_primeFactors.mpr ⟨hq, hqP, hP_sq.ne_zero⟩
      exact h q hq_mem hqm
    · intro hgcd p hp hpm
      have hpP : p ∣ P := Finset.dvd_prod_of_mem _ hp
      have hpd : p ∣ Nat.gcd m P := Nat.dvd_gcd hpm hpP
      rw [hgcd] at hpd
      exact (hP_prime p hp).not_dvd_one hpd
  have hsift_eq :
      ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)).card : ℝ) =
        ∑ m ∈ A, (if Nat.gcd m P = 1 then (1 : ℝ) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    by_cases h : ∀ p ∈ z.primesBelow, ¬ p ∣ m
    · rw [ite_eq_left h, ite_eq_left ((hg_iff m hm).mp h)]; norm_num
    · have h' : Nat.gcd m P ≠ 1 := fun heq ↦ h ((hg_iff m hm).mpr heq)
      rw [ite_eq_right h, ite_eq_right h']; norm_num
  have hpoint : ∀ m ∈ A,
      (∑ d ∈ (riLowerSet D z).filter (· ∣ Nat.gcd m P), (ArithmeticFunction.moebius d : ℝ)) ≤
        (if Nat.gcd m P = 1 then (1 : ℝ) else 0) ∧
      (if Nat.gcd m P = 1 then (1 : ℝ) else 0) ≤
        (∑ d ∈ (riUpperSet D z).filter (· ∣ Nat.gcd m P), (ArithmeticFunction.moebius d : ℝ)) := by
    intro m _
    refine ri_buchstab_sign_inequalities hD hzD (Squarefree.gcd_right m hP_sq) fun p hp ↦ ?_
    have hpP : p ∈ P.primeFactors :=
      Nat.primeFactors_mono (Nat.gcd_dvd_right m P) hP_sq.ne_zero hp
    rw [hP_pf, Nat.mem_primesBelow] at hpP
    exact hpP.1
  have hlow_sum :
      (∑ d ∈ riLowerSet D z,
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)) =
        ∑ m ∈ A, ∑ d ∈ (riLowerSet D z).filter (· ∣ Nat.gcd m P),
          (ArithmeticFunction.moebius d : ℝ) := by
    calc ∑ d ∈ riLowerSet D z,
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)
      _ = ∑ d ∈ riLowerSet D z, ∑ m ∈ A,
          (if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
      _ = ∑ m ∈ A, ∑ d ∈ riLowerSet D z,
          (if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) := Finset.sum_comm
      _ = ∑ m ∈ A, ∑ d ∈ (riLowerSet D z).filter (· ∣ Nat.gcd m P),
          (ArithmeticFunction.moebius d : ℝ) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext d
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro hd
        exact ⟨fun hdm ↦ Nat.dvd_gcd hdm (hd_dvd_P_of_low d hd), fun hdg ↦ hdg.trans (Nat.gcd_dvd_left m P)⟩
  have hup_sum :
      (∑ d ∈ riUpperSet D z,
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)) =
        ∑ m ∈ A, ∑ d ∈ (riUpperSet D z).filter (· ∣ Nat.gcd m P),
          (ArithmeticFunction.moebius d : ℝ) := by
    calc ∑ d ∈ riUpperSet D z,
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)
      _ = ∑ d ∈ riUpperSet D z, ∑ m ∈ A,
          (if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
      _ = ∑ m ∈ A, ∑ d ∈ riUpperSet D z,
          (if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) := Finset.sum_comm
      _ = ∑ m ∈ A, ∑ d ∈ (riUpperSet D z).filter (· ∣ Nat.gcd m P),
          (ArithmeticFunction.moebius d : ℝ) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext d
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro hd
        exact ⟨fun hdm ↦ Nat.dvd_gcd hdm (hd_dvd_P_of_up d hd), fun hdg ↦ hdg.trans (Nat.gcd_dvd_left m P)⟩
  rw [hsift_eq, hlow_sum, hup_sum]
  exact ⟨Finset.sum_le_sum fun m hm ↦ (hpoint m hm).1, Finset.sum_le_sum fun m hm ↦ (hpoint m hm).2⟩

/-- **A2_01d.3 (Exact Buchstab Recursion for Rosser–Iwaniec Main Terms `G⁺(D, z)` and `G⁻(D, z)`)**:
For `1 ≤ D` and `2 ≤ z₀ ≤ z` with `(z : ℝ) ≤ D`, `G⁺` and `G⁻` satisfy the exact coupled Buchstab
identities over primes `p ∈ [z₀, z)`. -/
theorem ri_mainSum_buchstab_recursion {D : ℝ} (hD : 1 ≤ D) {z₀ z : ℕ}
    (hz₀ : 2 ≤ z₀) (hz : z₀ ≤ z) (hzD : (z : ℝ) ≤ D) :
    riMainUpper D z = riMainUpper D z₀ -
      ∑ p ∈ (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ (p : ℝ) ^ 3 < D),
        (1 / (p : ℝ)) * riMainLower (D / (p : ℝ)) p ∧
    riMainLower D z = riMainLower D z₀ -
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
        (1 / (p : ℝ)) * riMainUpper (D / (p : ℝ)) p := by
  have _ := hz₀
  have hsub_up : riUpperSet D z₀ ⊆ riUpperSet D z := by
    intro d hd
    rw [riUpperSet_mem_iff hD] at hd ⊢
    exact ⟨hd.1, fun p hp ↦ lt_of_lt_of_le (hd.2.1 p hp) hz, hd.2.2⟩
  have hsub_low : riLowerSet D z₀ ⊆ riLowerSet D z := by
    intro d hd
    have hz₀D : (z₀ : ℝ) ≤ D := le_trans (Nat.cast_le.mpr hz) hzD
    rw [riLowerSet_mem_iff hD hz₀D] at hd
    rw [riLowerSet_mem_iff hD hzD]
    exact ⟨hd.1, fun p hp ↦ lt_of_lt_of_le (hd.2.1 p hp) hz, hd.2.2⟩
  constructor
  · -- Upper recursion
    set S := (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ (p : ℝ) ^ 3 < D)
    set T : ℕ → Finset ℕ := fun p ↦ riLowerSet (D / (p : ℝ)) p
    have hp_facts : ∀ p ∈ S, p.Prime ∧ z₀ ≤ p ∧ p < z ∧ (p : ℝ) ^ 3 < D ∧
        (1 : ℝ) ≤ D / (p : ℝ) ∧ (p : ℝ) ≤ D / (p : ℝ) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow] at hp
      have hp_prime : p.Prime := hp.1.1.2
      have hp_lt_z : p < z := hp.1.1.1
      have hp_ge_z₀ : z₀ ≤ p := by
        by_contra hlt
        exact hp.1.2 ⟨lt_of_not_ge hlt, hp_prime⟩
      have hp3 : (p : ℝ) ^ 3 < D := hp.2
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have hp_sq_le_cube : (p : ℝ) * (p : ℝ) ≤ (p : ℝ) ^ 3 := by nlinarith
      have hp_le_Dp : (p : ℝ) ≤ D / (p : ℝ) := (le_div_iff₀ hp_pos).mpr (hp_sq_le_cube.trans hp3.le)
      have h1_Dp : (1 : ℝ) ≤ D / (p : ℝ) := le_trans (by linarith) hp_le_Dp
      exact ⟨hp_prime, hp_ge_z₀, hp_lt_z, hp3, h1_Dp, hp_le_Dp⟩
    have hdisj : Set.PairwiseDisjoint (S : Set ℕ) (fun p ↦ (T p).image (p * ·)) := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro d hd₁ hd₂
      rw [Finset.mem_image] at hd₁ hd₂
      obtain ⟨d₁, hd₁_mem, rfl⟩ := hd₁
      obtain ⟨d₂, hd₂_mem, heq⟩ := hd₂
      obtain ⟨hp₁_prime, _, _, _, h1_Dp₁, hp₁_le⟩ := hp_facts p₁ hp₁
      obtain ⟨hp₂_prime, _, _, _, h1_Dp₂, hp₂_le⟩ := hp_facts p₂ hp₂
      rw [riLowerSet_mem_iff h1_Dp₁ hp₁_le] at hd₁_mem
      rw [riLowerSet_mem_iff h1_Dp₂ hp₂_le] at hd₂_mem
      have hp₂_dvd : p₂ ∣ p₁ * d₁ := ⟨d₂, heq.symm⟩
      have hp₂_ndvd_p₁ : ¬ p₂ ∣ p₁ := fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp₂_prime hp₁_prime).mp h).symm
      have hp₂_dvd_d₁ : p₂ ∣ d₁ := (hp₂_prime.coprime_iff_not_dvd.mpr hp₂_ndvd_p₁).dvd_of_dvd_mul_left hp₂_dvd
      have hp₂_lt_p₁ : p₂ < p₁ := hd₁_mem.2.1 p₂ (Nat.mem_primeFactors.mpr ⟨hp₂_prime, hp₂_dvd_d₁, hd₁_mem.1.ne_zero⟩)
      have hp₁_dvd : p₁ ∣ p₂ * d₂ := ⟨d₁, heq⟩
      have hp₁_ndvd_p₂ : ¬ p₁ ∣ p₂ := fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp₁_prime hp₂_prime).mp h)
      have hp₁_dvd_d₂ : p₁ ∣ d₂ := (hp₁_prime.coprime_iff_not_dvd.mpr hp₁_ndvd_p₂).dvd_of_dvd_mul_left hp₁_dvd
      have hp₁_lt_p₂ : p₁ < p₂ := hd₂_mem.2.1 p₁ (Nat.mem_primeFactors.mpr ⟨hp₁_prime, hp₁_dvd_d₂, hd₂_mem.1.ne_zero⟩)
      omega
    have hbi : S.biUnion (fun p ↦ (T p).image (p * ·)) = riUpperSet D z \ riUpperSet D z₀ := by
      ext d
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff, riUpperSet_mem_iff hD]
      constructor
      · rintro ⟨p, hp, d', hd', rfl⟩
        obtain ⟨hp_prime, hp_ge_z₀, hp_lt_z, hp3, h1_Dp, hp_le_Dp⟩ := hp_facts p hp
        rw [riLowerSet_mem_iff h1_Dp hp_le_Dp] at hd'
        have hp_not_mem : p ∉ d'.primeFactors := fun h ↦ lt_irrefl p (hd'.2.1 p h)
        have hcop : Nat.Coprime p d' := hp_prime.coprime_iff_not_dvd.mpr
          fun h ↦ hp_not_mem (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hd'.1.ne_zero⟩)
        have hsq : Squarefree (p * d') := (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, hd'.1⟩
        have hpf : (p * d').primeFactors = insert p d'.primeFactors := by
          rw [Nat.primeFactors_mul hp_prime.ne_zero hd'.1.ne_zero, hp_prime.primeFactors,
            Finset.singleton_union]
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
        refine ⟨⟨hsq, fun q hq ↦ ?_, ?_⟩, ?_⟩
        · rw [hpf, Finset.mem_insert] at hq
          rcases hq with rfl | hq'
          · exact hp_lt_z
          · exact lt_trans (hd'.2.1 q hq') hp_lt_z
        · rw [riDescPrimes_cons hp_prime hd'.1 hd'.2.1, riUpperList_cons hp_pos]
          exact ⟨hp3, hd'.2.2⟩
        · rintro ⟨_, hlt_z₀, _⟩
          have hp_mem_pf : p ∈ (p * d').primeFactors := by rw [hpf]; exact Finset.mem_insert_self p _
          exact absurd (hlt_z₀ p hp_mem_pf) (not_lt.mpr hp_ge_z₀)
      · rintro ⟨⟨hsq, hlt_z, hup⟩, hnot_z₀⟩
        have hex : ∃ q ∈ d.primeFactors, z₀ ≤ q := by
          by_contra hnone
          push Not at hnone
          exact hnot_z₀ ⟨hsq, hnone, hup⟩
        have hne : d.primeFactors.Nonempty := let ⟨q, hq, _⟩ := hex; ⟨q, hq⟩
        set p := d.primeFactors.max' hne
        have hp_mem : p ∈ d.primeFactors := Finset.max'_mem d.primeFactors hne
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hp_lt_z : p < z := hlt_z p hp_mem
        have hp_ge_z₀ : z₀ ≤ p := by
          obtain ⟨q, hq, hqz₀⟩ := hex
          exact le_trans hqz₀ (Finset.le_max' d.primeFactors q hq)
        have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem
        set d' := d / p
        have hd_eq : d = p * d' := (Nat.mul_div_cancel' hp_dvd).symm
        have hd'_sq : Squarefree d' := by rw [hd_eq] at hsq; exact hsq.of_mul_right
        have hcop : Nat.Coprime p d' := by rw [hd_eq] at hsq; exact Nat.coprime_of_squarefree_mul hsq
        have hp_not_mem : p ∉ d'.primeFactors := fun h ↦
          hp_prime.not_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors h))
        have hd'_max : ∀ q ∈ d'.primeFactors, q < p := by
          intro q hq
          have hq_mem : q ∈ d.primeFactors := by
            rw [hd_eq, Nat.primeFactors_mul hp_prime.ne_zero hd'_sq.ne_zero]
            exact Finset.mem_union_right _ hq
          exact lt_of_le_of_ne (Finset.le_max' d.primeFactors q hq_mem) (fun heq ↦ hp_not_mem (heq ▸ hq))
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
        have hdesc : riDescPrimes d = p :: riDescPrimes d' := by
          rw [hd_eq]; exact riDescPrimes_cons hp_prime hd'_sq hd'_max
        rw [hdesc, riUpperList_cons hp_pos] at hup
        have hp_in_S : p ∈ S := by
          rw [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow]
          exact ⟨⟨⟨hp_lt_z, hp_prime⟩, fun h ↦ absurd h.1 (not_lt.mpr hp_ge_z₀)⟩, hup.1⟩
        obtain ⟨_, _, _, _, h1_Dp, hp_le_Dp⟩ := hp_facts p hp_in_S
        refine ⟨p, hp_in_S, d', ?_, hd_eq.symm⟩
        rw [riLowerSet_mem_iff h1_Dp hp_le_Dp]
        exact ⟨hd'_sq, hd'_max, hup.2⟩
    have hsum_diff :
        ∑ d ∈ riUpperSet D z \ riUpperSet D z₀, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) =
          - ∑ p ∈ S, (1 / (p : ℝ)) * riMainLower (D / (p : ℝ)) p := by
      rw [← hbi, Finset.sum_biUnion hdisj, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨hp_prime, _, _, _, _, _⟩ := hp_facts p hp
      rw [Finset.sum_image]
      · rw [riMainLower, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d' hd' ↦ ?_
        obtain ⟨_, _, _, _, h1_Dp, hp_le_Dp⟩ := hp_facts p hp
        rw [riLowerSet_mem_iff h1_Dp hp_le_Dp] at hd'
        have hp_not_dvd : ¬ p ∣ d' := fun h ↦
          lt_irrefl p (hd'.2.1 p (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hd'.1.ne_zero⟩))
        rw [moebius_mul_prime_of_not_dvd hp_prime hp_not_dvd, Int.cast_neg, Nat.cast_mul]
        ring
      · intro a _ b _ hab
        exact mul_left_cancel₀ hp_prime.ne_zero hab
    have hsplit := Finset.sum_sdiff hsub_up (f := fun d ↦ (ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
    change ∑ d ∈ riUpperSet D z \ riUpperSet D z₀, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) +
      riMainUpper D z₀ = riMainUpper D z at hsplit
    rw [← hsplit, hsum_diff]
    ring
  · -- Lower recursion
    set S := z.primesBelow \ z₀.primesBelow
    set T : ℕ → Finset ℕ := fun p ↦ riUpperSet (D / (p : ℝ)) p
    have hp_facts : ∀ p ∈ S, p.Prime ∧ z₀ ≤ p ∧ p < z ∧ (1 : ℝ) ≤ D / (p : ℝ) := by
      intro p hp
      rw [Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow] at hp
      have hp_prime : p.Prime := hp.1.2
      have hp_lt_z : p < z := hp.1.1
      have hp_ge_z₀ : z₀ ≤ p := by
        by_contra hlt
        exact hp.2 ⟨lt_of_not_ge hlt, hp_prime⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have hp_le_D : (p : ℝ) ≤ D := le_trans (Nat.cast_le.mpr hp_lt_z.le) hzD
      have h1_Dp : (1 : ℝ) ≤ D / (p : ℝ) := (le_div_iff₀ hp_pos).mpr (by simpa using hp_le_D)
      exact ⟨hp_prime, hp_ge_z₀, hp_lt_z, h1_Dp⟩
    have hdisj : Set.PairwiseDisjoint (S : Set ℕ) (fun p ↦ (T p).image (p * ·)) := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro d hd₁ hd₂
      rw [Finset.mem_image] at hd₁ hd₂
      obtain ⟨d₁, hd₁_mem, rfl⟩ := hd₁
      obtain ⟨d₂, hd₂_mem, heq⟩ := hd₂
      obtain ⟨hp₁_prime, _, _, h1_Dp₁⟩ := hp_facts p₁ hp₁
      obtain ⟨hp₂_prime, _, _, h1_Dp₂⟩ := hp_facts p₂ hp₂
      rw [riUpperSet_mem_iff h1_Dp₁] at hd₁_mem
      rw [riUpperSet_mem_iff h1_Dp₂] at hd₂_mem
      have hp₂_dvd : p₂ ∣ p₁ * d₁ := ⟨d₂, heq.symm⟩
      have hp₂_ndvd_p₁ : ¬ p₂ ∣ p₁ := fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp₂_prime hp₁_prime).mp h).symm
      have hp₂_dvd_d₁ : p₂ ∣ d₁ := (hp₂_prime.coprime_iff_not_dvd.mpr hp₂_ndvd_p₁).dvd_of_dvd_mul_left hp₂_dvd
      have hp₂_lt_p₁ : p₂ < p₁ := hd₁_mem.2.1 p₂ (Nat.mem_primeFactors.mpr ⟨hp₂_prime, hp₂_dvd_d₁, hd₁_mem.1.ne_zero⟩)
      have hp₁_dvd : p₁ ∣ p₂ * d₂ := ⟨d₁, heq⟩
      have hp₁_ndvd_p₂ : ¬ p₁ ∣ p₂ := fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp₁_prime hp₂_prime).mp h)
      have hp₁_dvd_d₂ : p₁ ∣ d₂ := (hp₁_prime.coprime_iff_not_dvd.mpr hp₁_ndvd_p₂).dvd_of_dvd_mul_left hp₁_dvd
      have hp₁_lt_p₂ : p₁ < p₂ := hd₂_mem.2.1 p₁ (Nat.mem_primeFactors.mpr ⟨hp₁_prime, hp₁_dvd_d₂, hd₂_mem.1.ne_zero⟩)
      omega
    have hz₀D : (z₀ : ℝ) ≤ D := le_trans (Nat.cast_le.mpr hz) hzD
    have hbi : S.biUnion (fun p ↦ (T p).image (p * ·)) = riLowerSet D z \ riLowerSet D z₀ := by
      ext d
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff,
        riLowerSet_mem_iff hD hzD, riLowerSet_mem_iff hD hz₀D]
      constructor
      · rintro ⟨p, hp, d', hd', rfl⟩
        obtain ⟨hp_prime, hp_ge_z₀, hp_lt_z, h1_Dp⟩ := hp_facts p hp
        rw [riUpperSet_mem_iff h1_Dp] at hd'
        have hp_not_mem : p ∉ d'.primeFactors := fun h ↦ lt_irrefl p (hd'.2.1 p h)
        have hcop : Nat.Coprime p d' := hp_prime.coprime_iff_not_dvd.mpr
          fun h ↦ hp_not_mem (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hd'.1.ne_zero⟩)
        have hsq : Squarefree (p * d') := (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, hd'.1⟩
        have hpf : (p * d').primeFactors = insert p d'.primeFactors := by
          rw [Nat.primeFactors_mul hp_prime.ne_zero hd'.1.ne_zero, hp_prime.primeFactors,
            Finset.singleton_union]
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
        refine ⟨⟨hsq, fun q hq ↦ ?_, ?_⟩, ?_⟩
        · rw [hpf, Finset.mem_insert] at hq
          rcases hq with rfl | hq'
          · exact hp_lt_z
          · exact lt_trans (hd'.2.1 q hq') hp_lt_z
        · rw [riDescPrimes_cons hp_prime hd'.1 hd'.2.1, riLowerList_cons hp_pos]
          exact hd'.2.2
        · rintro ⟨_, hlt_z₀, _⟩
          have hp_mem_pf : p ∈ (p * d').primeFactors := by rw [hpf]; exact Finset.mem_insert_self p _
          exact absurd (hlt_z₀ p hp_mem_pf) (not_lt.mpr hp_ge_z₀)
      · rintro ⟨⟨hsq, hlt_z, hlo⟩, hnot_z₀⟩
        have hex : ∃ q ∈ d.primeFactors, z₀ ≤ q := by
          by_contra hnone
          push Not at hnone
          exact hnot_z₀ ⟨hsq, hnone, hlo⟩
        have hne : d.primeFactors.Nonempty := let ⟨q, hq, _⟩ := hex; ⟨q, hq⟩
        set p := d.primeFactors.max' hne
        have hp_mem : p ∈ d.primeFactors := Finset.max'_mem d.primeFactors hne
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hp_lt_z : p < z := hlt_z p hp_mem
        have hp_ge_z₀ : z₀ ≤ p := by
          obtain ⟨q, hq, hqz₀⟩ := hex
          exact le_trans hqz₀ (Finset.le_max' d.primeFactors q hq)
        have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem
        set d' := d / p
        have hd_eq : d = p * d' := (Nat.mul_div_cancel' hp_dvd).symm
        have hd'_sq : Squarefree d' := by rw [hd_eq] at hsq; exact hsq.of_mul_right
        have hcop : Nat.Coprime p d' := by rw [hd_eq] at hsq; exact Nat.coprime_of_squarefree_mul hsq
        have hp_not_mem : p ∉ d'.primeFactors := fun h ↦
          hp_prime.not_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors h))
        have hd'_max : ∀ q ∈ d'.primeFactors, q < p := by
          intro q hq
          have hq_mem : q ∈ d.primeFactors := by
            rw [hd_eq, Nat.primeFactors_mul hp_prime.ne_zero hd'_sq.ne_zero]
            exact Finset.mem_union_right _ hq
          exact lt_of_le_of_ne (Finset.le_max' d.primeFactors q hq_mem) (fun heq ↦ hp_not_mem (heq ▸ hq))
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
        have hdesc : riDescPrimes d = p :: riDescPrimes d' := by
          rw [hd_eq]; exact riDescPrimes_cons hp_prime hd'_sq hd'_max
        rw [hdesc, riLowerList_cons hp_pos] at hlo
        have hp_in_S : p ∈ S := by
          rw [Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow]
          exact ⟨⟨hp_lt_z, hp_prime⟩, fun h ↦ absurd h.1 (not_lt.mpr hp_ge_z₀)⟩
        obtain ⟨_, _, _, h1_Dp⟩ := hp_facts p hp_in_S
        refine ⟨p, hp_in_S, d', ?_, hd_eq.symm⟩
        rw [riUpperSet_mem_iff h1_Dp]
        exact ⟨hd'_sq, hd'_max, hlo⟩
    have hsum_diff :
        ∑ d ∈ riLowerSet D z \ riLowerSet D z₀, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) =
          - ∑ p ∈ S, (1 / (p : ℝ)) * riMainUpper (D / (p : ℝ)) p := by
      rw [← hbi, Finset.sum_biUnion hdisj, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨hp_prime, _, _, h1_Dp⟩ := hp_facts p hp
      rw [Finset.sum_image]
      · rw [riMainUpper, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d' hd' ↦ ?_
        rw [riUpperSet_mem_iff h1_Dp] at hd'
        have hp_not_dvd : ¬ p ∣ d' := fun h ↦
          lt_irrefl p (hd'.2.1 p (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hd'.1.ne_zero⟩))
        rw [moebius_mul_prime_of_not_dvd hp_prime hp_not_dvd, Int.cast_neg, Nat.cast_mul]
        ring
      · intro a _ b _ hab
        exact mul_left_cancel₀ hp_prime.ne_zero hab
    have hsplit := Finset.sum_sdiff hsub_low (f := fun d ↦ (ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
    change ∑ d ∈ riLowerSet D z \ riLowerSet D z₀, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) +
      riMainLower D z₀ = riMainLower D z at hsplit
    rw [← hsplit, hsum_diff]
    ring

/-- **A2_01d.4 (Iwaniec's Greedy Well-Factorability Lemma & `𝒟±` Implication)**:
1. Every descending list `L` of reals `≥ 1` satisfying `(∏_{j < i} L_j) * L_i^2 < D` for all `i`
   admits, for every `M₀, R₀ ≥ 1` with `M₀ * R₀ = D`, a partition into sublists `A, B` with
   `A.prod ≤ M₀`, `B.prod ≤ R₀`, and `A.prod * B.prod = L.prod`.
2. Both `riUpperList D L` and `(∀ p ∈ L, (p : ℝ) ^ 2 < D) ∧ riLowerList D L` (for descending `L`
   of integers `≥ 1`) imply the all-index square condition `(((L.take i).prod : ℕ) : ℝ) * (L[i] : ℝ)^2 < D`. -/
theorem greedy_well_factorable_of_sq_lt :
    (∀ (L : List ℝ) (D M₀ R₀ : ℝ),
      L.Pairwise (· ≥ ·) →
      (∀ x ∈ L, 1 ≤ x) →
      0 < D → 1 ≤ M₀ → 1 ≤ R₀ → M₀ * R₀ = D →
      (∀ i : ℕ, (hi : i < L.length) → (L.take i).prod * (L[i]'hi) ^ 2 < D) →
      ∃ A B : List ℝ, A.prod ≤ M₀ ∧ B.prod ≤ R₀ ∧ A.prod * B.prod = L.prod) ∧
    (∀ (L : List ℕ) (D : ℝ),
      L.Pairwise (· ≥ ·) →
      (∀ p ∈ L, 1 ≤ p) →
      (riUpperList D L ∨ ((∀ p ∈ L, (p : ℝ) ^ 2 < D) ∧ riLowerList D L)) →
      ∀ i : ℕ, (hi : i < L.length) →
        (((L.take i).prod : ℕ) : ℝ) * ((L[i]'hi : ℕ) : ℝ) ^ 2 < D) := by
  constructor
  · intro L D M₀ R₀ _ hL_ge _ hM₀ hR₀ hMR hsq
    have hprefix : ∀ i : ℕ, i ≤ L.length →
        ∃ A B : List ℝ, 1 ≤ A.prod ∧ A.prod ≤ M₀ ∧ 1 ≤ B.prod ∧ B.prod ≤ R₀ ∧
          A.prod * B.prod = (L.take i).prod := by
      intro i
      induction i with
      | zero =>
        intro _
        exact ⟨[], [], by simp, by simpa using hM₀, by simp, by simpa using hR₀, by simp⟩
      | succ i ih =>
        intro hi_le
        have hi : i < L.length := Nat.lt_of_succ_le hi_le
        obtain ⟨A, B, hA1, hAM, hB1, hBR, hAB⟩ := ih hi.le
        set x := L[i]'hi
        have hx1 : 1 ≤ x := hL_ge x (List.getElem_mem hi)
        have htake : (L.take (i + 1)).prod = (L.take i).prod * x := by
          rw [List.take_succ_eq_append_getElem hi, List.prod_append, List.prod_singleton]
        by_cases hfit : x * A.prod ≤ M₀
        · refine ⟨x :: A, B, ?_, ?_, hB1, hBR, ?_⟩
          · rw [List.prod_cons]; nlinarith
          · rw [List.prod_cons]; exact hfit
          · rw [List.prod_cons, htake, ← hAB]; ring
        · push Not at hfit
          have hxB : x * B.prod ≤ R₀ := by
            by_contra hbig
            push Not at hbig
            have hM₀_pos : 0 < M₀ := by linarith
            have hxA_pos : 0 < x * A.prod := by nlinarith
            have hmul : M₀ * R₀ < (x * A.prod) * (x * B.prod) :=
              mul_lt_mul'' hfit hbig hM₀_pos.le (by nlinarith)
            have hsq_i := hsq i hi
            have heq : (x * A.prod) * (x * B.prod) = (L.take i).prod * x ^ 2 := by
              rw [← hAB]; ring
            linarith
          refine ⟨A, x :: B, hA1, hAM, ?_, ?_, ?_⟩
          · rw [List.prod_cons]; nlinarith
          · rw [List.prod_cons]; exact hxB
          · rw [List.prod_cons, htake, ← hAB]; ring
    obtain ⟨A, B, _, hAM, _, hBR, hAB⟩ := hprefix L.length le_rfl
    rw [List.take_of_length_le le_rfl] at hAB
    exact ⟨A, B, hAM, hBR, hAB⟩
  · intro L D hpair hge hri i hi
    rcases hri with hup | ⟨hsq_all, hlo⟩
    · by_cases heven : i % 2 = 0
      · have hcond := hup i hi heven
        have h1 : (1 : ℝ) ≤ (L[i]'hi : ℝ) := by exact_mod_cast hge (L[i]'hi) (List.getElem_mem hi)
        have hpow : (L[i]'hi : ℝ) ^ 2 ≤ (L[i]'hi : ℝ) ^ 3 := by nlinarith
        have htake_nn : (0 : ℝ) ≤ ((L.take i).prod : ℕ) := Nat.cast_nonneg _
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow htake_nn) hcond
      · have hi_pos : 1 ≤ i := by omega
        set k := i - 1
        have hk : k < L.length := by omega
        have hcond := hup k hk (by omega)
        have htake : (L.take i).prod = (L.take k).prod * L[k]'hk := by
          have : i = k + 1 := by omega
          rw [this, list_prod_take_succ_nat hk]
        have hle : (L[i]'hi : ℝ) ≤ (L[k]'hk : ℝ) := by
          exact_mod_cast (List.pairwise_iff_getElem.mp hpair) k i hk hi (by omega)
        have hnonneg_i : (0 : ℝ) ≤ (L[i]'hi : ℝ) := Nat.cast_nonneg _
        have hnonneg_k : (0 : ℝ) ≤ (L[k]'hk : ℝ) := Nat.cast_nonneg _
        have hsq_le : (L[i]'hi : ℝ) ^ 2 ≤ (L[k]'hk : ℝ) ^ 2 := by nlinarith
        have hpow : (L[k]'hk : ℝ) * (L[i]'hi : ℝ) ^ 2 ≤ (L[k]'hk : ℝ) ^ 3 := by nlinarith
        have htake_nn : (0 : ℝ) ≤ ((L.take k).prod : ℕ) := Nat.cast_nonneg _
        rw [htake, Nat.cast_mul, mul_assoc]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow htake_nn) hcond
    · by_cases hi0 : i = 0
      · subst hi0
        simpa using hsq_all (L[0]'hi) (List.getElem_mem hi)
      · by_cases hodd : i % 2 = 1
        · have hcond := hlo i hi hodd
          have h1 : (1 : ℝ) ≤ (L[i]'hi : ℝ) := by exact_mod_cast hge (L[i]'hi) (List.getElem_mem hi)
          have hpow : (L[i]'hi : ℝ) ^ 2 ≤ (L[i]'hi : ℝ) ^ 3 := by nlinarith
          have htake_nn : (0 : ℝ) ≤ ((L.take i).prod : ℕ) := Nat.cast_nonneg _
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow htake_nn) hcond
        · have hi_pos : 1 ≤ i := by omega
          set k := i - 1
          have hk : k < L.length := by omega
          have hcond := hlo k hk (by omega)
          have htake : (L.take i).prod = (L.take k).prod * L[k]'hk := by
            have : i = k + 1 := by omega
            rw [this, list_prod_take_succ_nat hk]
          have hle : (L[i]'hi : ℝ) ≤ (L[k]'hk : ℝ) := by
            exact_mod_cast (List.pairwise_iff_getElem.mp hpair) k i hk hi (by omega)
          have hnonneg_i : (0 : ℝ) ≤ (L[i]'hi : ℝ) := Nat.cast_nonneg _
          have hnonneg_k : (0 : ℝ) ≤ (L[k]'hk : ℝ) := Nat.cast_nonneg _
          have hsq_le : (L[i]'hi : ℝ) ^ 2 ≤ (L[k]'hk : ℝ) ^ 2 := by nlinarith
          have hpow : (L[k]'hk : ℝ) * (L[i]'hi : ℝ) ^ 2 ≤ (L[k]'hk : ℝ) ^ 3 := by nlinarith
          have htake_nn : (0 : ℝ) ≤ ((L.take k).prod : ℕ) := Nat.cast_nonneg _
          rw [htake, Nat.cast_mul, mul_assoc]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow htake_nn) hcond

end Andrica
