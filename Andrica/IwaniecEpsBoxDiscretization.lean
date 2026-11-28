import Andrica.RosserIwaniecComb
import Andrica.MertensProductAsymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Task `A2_04a` — Iwaniec Box-Quantized Rosser–Iwaniec Sieve & Bilinear Decoupling

Isolated Neon proof task (`Andrica/Tasks/A2_04a_IwaniecEpsBoxDiscretization.lean`).
Implements Iwaniec's box-quantized Rosser–Iwaniec `β = 2` sieve and well-factorable bilinear
decoupling for Track A2 `P₂` (`A2_04` at level `D = X^{0.585}`):

1. **Generalized Majorant Rosser–Iwaniec Sieve (`riBoxUpperList`, `riBoxLowerList`)**:
   For ANY monotone prime majorant `E : ℕ → ℝ` (`∀ p ≥ 1, (p : ℝ) ≤ E p` and `Monotone E`),
   replaces `p` by `E p` inside `riUpperList` / `riLowerList` (so the sieve condition depends
   ONLY on the tuple of box indices `j_i = boxIdx p_i`, NOT on the individual primes!).
   Proves `riBox_siftedCount_bounds` (`A2_04a.1`): exact lower and upper combinatorial sieve
   bounds on any finite `A : Finset ℕ` (`∀ m ∈ A, 0 < m`), plus the exact Buchstab recursion for
   `riBoxMainUpper` and `riBoxMainLower`!
2. **Greedy Box-Tuple Bilinear Factorization (`riBox_tuple_bilinear_factorization`, `A2_04a.2`)**:
   For any descending list `T : List ℕ` of box indices (`j₁ ≥ j₂ ≥ ... ≥ j_k`), box-upper values
   `B : ℕ → ℝ` (`Monotone B`, `∀ j, 1 ≤ B j`), and `D, M₀, R₀ : ℝ` (`1 ≤ M₀`, `1 ≤ R₀`, `M₀ * R₀ = D`):
   whenever `T` satisfies the box-level upper condition (or lower condition + `(B j)^2 < D`),
   `greedy_well_factorable_of_sq_lt` (`A2_01d.4`) yields a **FIXED** boolean mask `mask : List Bool`
   (depending ONLY on `T, B, M₀, R₀`!) splitting `T` into `T_A` and `T_B` such that:
   - `(T_A.map B).prod ≤ M₀` and `(T_B.map B).prod ≤ R₀`,
   - every `d` matching box-tuple `T` factors as `d = m * r` with `m` matching `T_A` (`m ≤ M₀`),
     `r` matching `T_B` (`r ≤ R₀`), `Nat.Coprime m r`, and **exact** fiber multiplicity
     `multiplicity(T, T_A, T_B) = ∏ j ∈ T.toFinset, (T.count j).choose (T_A.count j) ≥ 1`!
3. **Non-Coprime Squarefree Decoupling Error (`noncoprime_bilinear_sqf_error_bound`, `A2_04a.3`)**:
   Bounds BOTH the actual interval count and the `H / (m * r)` main term of non-coprime pairs
   `(m, r) ∈ S_m ×ˢ S_r` (`¬ Nat.Coprime m r`, where `S_m, S_r` consist of squarefree `z₀`-rough
   `z`-smooth integers):
   - Actual count: `∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r), ((A.filter (m * r ∣ ·)).card : ℝ) ≤ ∑ n ∈ A.filter (fun n ↦ ∃ p ∈ z.primesBelow \ z₀.primesBelow, p ^ 2 ∣ n), ((n.divisors.card : ℝ) ^ 2)`.
   - Main term (`∀ m ∈ S_m, m ≤ D_bound`, `∀ r ∈ S_r, r ≤ D_bound`):
     `∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r), H / ((m * r : ℕ) : ℝ) ≤ (2 * H / (z₀ : ℝ)) * (∑ k ∈ Finset.Icc 1 D_bound, (1 / (k : ℝ))) ^ 2`.

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Finset ArithmeticFunction

/-- Box-majorized Rosser–Iwaniec `β = 2` upper-sieve condition on a descending prime list `L`. -/
def riBoxUpperList (D : ℝ) (E : ℕ → ℝ) (L : List ℕ) : Prop :=
  ∀ i : ℕ, (hi : i < L.length) → i % 2 = 0 →
    ((L.take i).map E).prod * (E (L[i]'hi)) ^ 3 < D

/-- Box-majorized Rosser–Iwaniec `β = 2` lower-sieve condition on a descending prime list `L`. -/
def riBoxLowerList (D : ℝ) (E : ℕ → ℝ) (L : List ℕ) : Prop :=
  ∀ i : ℕ, (hi : i < L.length) → i % 2 = 1 →
    ((L.take i).map E).prod * (E (L[i]'hi)) ^ 3 < D

/-- Box-majorized upper-sieve support set `𝒟⁺_E(D, z)`. -/
noncomputable def riBoxUpperSet (D : ℝ) (E : ℕ → ℝ) (z : ℕ) : Finset ℕ :=
  letI := Classical.decPred (fun d : ℕ ↦ riBoxUpperList D E (riDescPrimes d))
  (Finset.Icc 1 ⌊D⌋₊).filter (fun d ↦ Squarefree d ∧ (∀ p ∈ d.primeFactors, p < z) ∧
    riBoxUpperList D E (riDescPrimes d))

/-- Box-majorized lower-sieve support set `𝒟⁻_E(D, z)`. -/
noncomputable def riBoxLowerSet (D : ℝ) (E : ℕ → ℝ) (z : ℕ) : Finset ℕ :=
  letI := Classical.decPred (fun d : ℕ ↦ riBoxLowerList D E (riDescPrimes d))
  (Finset.Icc 1 ⌊D⌋₊).filter (fun d ↦ Squarefree d ∧ (∀ p ∈ d.primeFactors, p < z) ∧
    riBoxLowerList D E (riDescPrimes d))

/-- Box-majorized Rosser–Iwaniec upper main term `G⁺_E(D, z) = ∑_{d ∈ 𝒟⁺_E(D, z)} μ(d) / d`. -/
noncomputable def riBoxMainUpper (D : ℝ) (E : ℕ → ℝ) (z : ℕ) : ℝ :=
  ∑ d ∈ riBoxUpperSet D E z, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)

/-- Box-majorized Rosser–Iwaniec lower main term `G⁻_E(D, z) = ∑_{d ∈ 𝒟⁻_E(D, z)} μ(d) / d`. -/
noncomputable def riBoxMainLower (D : ℝ) (E : ℕ → ℝ) (z : ℕ) : ℝ :=
  ∑ d ∈ riBoxLowerSet D E z, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)

/-- Set of squarefree integers `d ≤ N` whose descending prime factors have box-index list `T`
under a box-assignment function `idx : ℕ → ℕ`. -/
def boxTupleSet (N : ℕ) (idx : ℕ → ℕ) (T : List ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun d ↦ Squarefree d ∧ (riDescPrimes d).map idx = T)

/-! ### Internal Helpers for `A2_04a.1` (Box-Majorized Rosser–Iwaniec Sieve) -/

private lemma riDescPrimes_one' : riDescPrimes 1 = [] := by
  simp [riDescPrimes]

private lemma mem_riDescPrimes' {d p : ℕ} : p ∈ riDescPrimes d ↔ p ∈ d.primeFactors := by
  simp [riDescPrimes]

private lemma riDescPrimes_pairwise' (d : ℕ) : (riDescPrimes d).Pairwise (· ≥ ·) :=
  Finset.pairwise_sort _ _

private lemma riDescPrimes_prod_eq' {d : ℕ} (hd : Squarefree d) : (riDescPrimes d).prod = d := by
  rw [← Multiset.prod_coe, riDescPrimes, Finset.sort_eq]
  have h := Nat.prod_primeFactors_of_squarefree hd
  rwa [Finset.prod_eq_multiset_prod, Multiset.map_id'] at h

private lemma riDescPrimes_cons' {p d' : ℕ} (hp : p.Prime) (hd' : Squarefree d')
    (hmax : ∀ q ∈ d'.primeFactors, q < p) :
    riDescPrimes (p * d') = p :: riDescPrimes d' := by
  have hp_not : p ∉ d'.primeFactors := fun h ↦ lt_irrefl p (hmax p h)
  have hpf : (p * d').primeFactors = Finset.cons p d'.primeFactors hp_not := by
    rw [Nat.primeFactors_mul hp.ne_zero hd'.ne_zero, hp.primeFactors,
      Finset.singleton_union, Finset.cons_eq_insert]
  rw [riDescPrimes, hpf]
  exact Finset.sort_cons (· ≥ ·) (fun q hq ↦ (hmax q hq).le) hp_not

private lemma list_prod_take_succ_nat' {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    (L.take (i + 1)).prod = (L.take i).prod * L[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.prod_append, List.prod_singleton]

private lemma list_prod_le_map {L : List ℕ} {E : ℕ → ℝ}
    (hE : ∀ x ∈ L, (x : ℝ) ≤ E x) : ((L.prod : ℕ) : ℝ) ≤ (L.map E).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons, Nat.cast_mul, List.map_cons, List.prod_cons]
    have ha : (a : ℝ) ≤ E a := hE a List.mem_cons_self
    have ht : ((t.prod : ℕ) : ℝ) ≤ (t.map E).prod :=
      ih fun x hx ↦ hE x (List.mem_cons_of_mem a hx)
    exact mul_le_mul ha ht (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) ha)

private lemma list_map_prod_nonneg {L : List ℕ} {E : ℕ → ℝ}
    (hE : ∀ x ∈ L, 0 ≤ E x) : 0 ≤ (L.map E).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_nonneg (hE a List.mem_cons_self) (ih fun x hx ↦ hE x (List.mem_cons_of_mem a hx))

private lemma riBoxUpperList_nil (D : ℝ) (E : ℕ → ℝ) : riBoxUpperList D E [] :=
  fun _ hi _ ↦ absurd hi (by simp)

private lemma riBoxLowerList_nil (D : ℝ) (E : ℕ → ℝ) : riBoxLowerList D E [] :=
  fun _ hi _ ↦ absurd hi (by simp)

private lemma riBoxUpperList_cons {D : ℝ} {E : ℕ → ℝ} {p : ℕ} (hp : 0 < E p) {L' : List ℕ} :
    riBoxUpperList D E (p :: L') ↔ (E p) ^ 3 < D ∧ riBoxLowerList (D / E p) E L' := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0 (by simp) rfl
      simpa using h0
    · intro j hj hmod
      have hj' := h (j + 1) (by simpa using hj) (by omega)
      simp only [List.take_succ_cons, List.map_cons, List.prod_cons, List.getElem_cons_succ] at hj'
      rw [lt_div_iff₀ hp]
      linarith
  · rintro ⟨hp3, hL'⟩ i hi hmod
    rcases i with _ | j
    · simpa using hp3
    · have hj : j < L'.length := by simpa using hi
      have hmod' : j % 2 = 1 := by omega
      have hj' := hL' j hj hmod'
      rw [lt_div_iff₀ hp] at hj'
      simp only [List.take_succ_cons, List.map_cons, List.prod_cons, List.getElem_cons_succ]
      linarith

private lemma riBoxLowerList_cons {D : ℝ} {E : ℕ → ℝ} {p : ℕ} (hp : 0 < E p) {L' : List ℕ} :
    riBoxLowerList D E (p :: L') ↔ riBoxUpperList (D / E p) E L' := by
  constructor
  · intro h j hj hmod
    have hj' := h (j + 1) (by simpa using hj) (by omega)
    simp only [List.take_succ_cons, List.map_cons, List.prod_cons, List.getElem_cons_succ] at hj'
    rw [lt_div_iff₀ hp]
    linarith
  · intro hL' i hi hmod
    rcases i with _ | j
    · omega
    · have hj : j < L'.length := by simpa using hi
      have hmod' : j % 2 = 0 := by omega
      have hj' := hL' j hj hmod'
      rw [lt_div_iff₀ hp] at hj'
      simp only [List.take_succ_cons, List.map_cons, List.prod_cons, List.getElem_cons_succ]
      linarith

private lemma riBoxUpperList_prod_lt {D : ℝ} {E : ℕ → ℝ} {L : List ℕ}
    (hpair : L.Pairwise (· ≥ ·)) (hge : ∀ x ∈ L, 2 ≤ x)
    (hE : ∀ x ∈ L, (x : ℝ) ≤ E x)
    (hL : riBoxUpperList D E L) (hne : L ≠ []) : (L.prod : ℝ) < D := by
  have hm_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hE_take : ∀ i, ((L.take i).prod : ℝ) ≤ ((L.take i).map E).prod := fun i ↦
    list_prod_le_map fun x hx ↦ hE x (List.mem_of_mem_take hx)
  have htake_nn : ∀ i, 0 ≤ ((L.take i).map E).prod := fun i ↦
    list_map_prod_nonneg fun x hx ↦ le_trans (Nat.cast_nonneg x) (hE x (List.mem_of_mem_take hx))
  by_cases hodd : L.length % 2 = 1
  · set i := L.length - 1
    have hi : i < L.length := by omega
    have hprod : L.prod = (L.take i).prod * L[i] := by
      have h1 : i + 1 = L.length := by omega
      calc L.prod = (L.take L.length).prod := by rw [List.take_of_length_le (le_refl L.length)]
        _ = (L.take (i + 1)).prod := by rw [h1]
        _ = (L.take i).prod * L[i] := list_prod_take_succ_nat' hi
    have hcond := hL i hi (by omega)
    have hge_i : (2 : ℝ) ≤ (L[i] : ℝ) := by exact_mod_cast hge L[i] (List.getElem_mem hi)
    have hEi : (L[i] : ℝ) ≤ E L[i] := hE L[i] (List.getElem_mem hi)
    have hpow2 : (L[i] : ℝ) ≤ (L[i] : ℝ) * (L[i] : ℝ) := by nlinarith
    have hpow1 : (L[i] : ℝ) ≤ (L[i] : ℝ) ^ 3 := by
      rw [show (L[i] : ℝ) ^ 3 = (L[i] : ℝ) * ((L[i] : ℝ) * (L[i] : ℝ)) by ring]
      nlinarith
    have hE3 : (L[i] : ℝ) ^ 3 ≤ (E L[i]) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hEi 3
    have hpow : (L[i] : ℝ) ≤ (E L[i]) ^ 3 := hpow1.trans hE3
    rw [hprod, Nat.cast_mul]
    have hmul : ((L.take i).prod : ℝ) * (L[i] : ℝ) ≤ ((L.take i).map E).prod * (E L[i]) ^ 3 :=
      mul_le_mul (hE_take i) hpow (Nat.cast_nonneg _) (htake_nn i)
    exact lt_of_le_of_lt hmul hcond
  · have hm2 : 2 ≤ L.length := by omega
    set i := L.length - 2
    have hi : i < L.length := by omega
    have hi1 : i + 1 < L.length := by omega
    have hprod : L.prod = (L.take i).prod * L[i] * L[i + 1] := by
      have h1 : i + 2 = L.length := by omega
      calc L.prod = (L.take L.length).prod := by rw [List.take_of_length_le (le_refl L.length)]
        _ = (L.take (i + 2)).prod := by rw [h1]
        _ = (L.take (i + 1)).prod * L[i + 1] := list_prod_take_succ_nat' hi1
        _ = (L.take i).prod * L[i] * L[i + 1] := by rw [list_prod_take_succ_nat' hi]
    have hcond := hL i hi (by omega)
    have hle : (L[i + 1] : ℝ) ≤ (L[i] : ℝ) := by
      exact_mod_cast (List.pairwise_iff_getElem.mp hpair) i (i + 1) hi hi1 (by omega)
    have hge_i : (2 : ℝ) ≤ (L[i] : ℝ) := by exact_mod_cast hge L[i] (List.getElem_mem hi)
    have hge_i1 : (0 : ℝ) ≤ (L[i + 1] : ℝ) := Nat.cast_nonneg _
    have hEi : (L[i] : ℝ) ≤ E L[i] := hE L[i] (List.getElem_mem hi)
    have hpow2 : (L[i] : ℝ) * (L[i + 1] : ℝ) ≤ (L[i] : ℝ) * (L[i] : ℝ) := by nlinarith
    have hpow1 : (L[i] : ℝ) * (L[i + 1] : ℝ) ≤ (L[i] : ℝ) ^ 3 := by
      rw [show (L[i] : ℝ) ^ 3 = (L[i] : ℝ) * ((L[i] : ℝ) * (L[i] : ℝ)) by ring]
      nlinarith
    have hE3 : (L[i] : ℝ) ^ 3 ≤ (E L[i]) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hEi 3
    have hpow : (L[i] : ℝ) * (L[i + 1] : ℝ) ≤ (E L[i]) ^ 3 := hpow1.trans hE3
    rw [hprod, Nat.cast_mul, Nat.cast_mul, mul_assoc]
    have hmul : ((L.take i).prod : ℝ) * ((L[i] : ℝ) * (L[i + 1] : ℝ)) ≤
        ((L.take i).map E).prod * (E L[i]) ^ 3 :=
      mul_le_mul (hE_take i) hpow (mul_nonneg (Nat.cast_nonneg _) hge_i1) (htake_nn i)
    exact lt_of_le_of_lt hmul hcond

private lemma riBoxLowerList_prod_le {D : ℝ} {E : ℕ → ℝ} {L : List ℕ}
    (hpair : L.Pairwise (· ≥ ·)) (hge : ∀ x ∈ L, 2 ≤ x)
    (hE : ∀ x ∈ L, (x : ℝ) ≤ E x) (hfirst : ∀ x ∈ L, (x : ℝ) ≤ D)
    (hL : riBoxLowerList D E L) (hne : L ≠ []) : (L.prod : ℝ) ≤ D := by
  have hm_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hE_take : ∀ i, ((L.take i).prod : ℝ) ≤ ((L.take i).map E).prod := fun i ↦
    list_prod_le_map fun x hx ↦ hE x (List.mem_of_mem_take hx)
  have htake_nn : ∀ i, 0 ≤ ((L.take i).map E).prod := fun i ↦
    list_map_prod_nonneg fun x hx ↦ le_trans (Nat.cast_nonneg x) (hE x (List.mem_of_mem_take hx))
  by_cases hm1 : L.length = 1
  · have hprod : L.prod = L[0] := by
      calc L.prod = (L.take L.length).prod := by rw [List.take_of_length_le (le_refl L.length)]
        _ = (L.take 1).prod := by rw [hm1]
        _ = (L.take 0).prod * L[0] := list_prod_take_succ_nat' (by omega)
        _ = L[0] := by simp
    rw [hprod]
    exact hfirst L[0] (List.getElem_mem (by omega))
  · have hm2 : 2 ≤ L.length := by omega
    by_cases heven : L.length % 2 = 0
    · set i := L.length - 1
      have hi : i < L.length := by omega
      have hprod : L.prod = (L.take i).prod * L[i] := by
        have h1 : i + 1 = L.length := by omega
        calc L.prod = (L.take L.length).prod := by rw [List.take_of_length_le (le_refl L.length)]
          _ = (L.take (i + 1)).prod := by rw [h1]
          _ = (L.take i).prod * L[i] := list_prod_take_succ_nat' hi
      have hcond := hL i hi (by omega)
      have hge_i : (2 : ℝ) ≤ (L[i] : ℝ) := by exact_mod_cast hge L[i] (List.getElem_mem hi)
      have hEi : (L[i] : ℝ) ≤ E L[i] := hE L[i] (List.getElem_mem hi)
      have hpow2 : (L[i] : ℝ) ≤ (L[i] : ℝ) * (L[i] : ℝ) := by nlinarith
      have hpow1 : (L[i] : ℝ) ≤ (L[i] : ℝ) ^ 3 := by
        rw [show (L[i] : ℝ) ^ 3 = (L[i] : ℝ) * ((L[i] : ℝ) * (L[i] : ℝ)) by ring]
        nlinarith
      have hE3 : (L[i] : ℝ) ^ 3 ≤ (E L[i]) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hEi 3
      have hpow : (L[i] : ℝ) ≤ (E L[i]) ^ 3 := hpow1.trans hE3
      rw [hprod, Nat.cast_mul]
      have hmul : ((L.take i).prod : ℝ) * (L[i] : ℝ) ≤ ((L.take i).map E).prod * (E L[i]) ^ 3 :=
        mul_le_mul (hE_take i) hpow (Nat.cast_nonneg _) (htake_nn i)
      exact (lt_of_le_of_lt hmul hcond).le
    · have hm3 : 3 ≤ L.length := by omega
      set i := L.length - 2
      have hi : i < L.length := by omega
      have hi1 : i + 1 < L.length := by omega
      have hprod : L.prod = (L.take i).prod * L[i] * L[i + 1] := by
        have h1 : i + 2 = L.length := by omega
        calc L.prod = (L.take L.length).prod := by rw [List.take_of_length_le (le_refl L.length)]
          _ = (L.take (i + 2)).prod := by rw [h1]
          _ = (L.take (i + 1)).prod * L[i + 1] := list_prod_take_succ_nat' hi1
          _ = (L.take i).prod * L[i] * L[i + 1] := by rw [list_prod_take_succ_nat' hi]
      have hcond := hL i hi (by omega)
      have hle : (L[i + 1] : ℝ) ≤ (L[i] : ℝ) := by
        exact_mod_cast (List.pairwise_iff_getElem.mp hpair) i (i + 1) hi hi1 (by omega)
      have hge_i : (2 : ℝ) ≤ (L[i] : ℝ) := by exact_mod_cast hge L[i] (List.getElem_mem hi)
      have hge_i1 : (0 : ℝ) ≤ (L[i + 1] : ℝ) := Nat.cast_nonneg _
      have hEi : (L[i] : ℝ) ≤ E L[i] := hE L[i] (List.getElem_mem hi)
      have hpow2 : (L[i] : ℝ) * (L[i + 1] : ℝ) ≤ (L[i] : ℝ) * (L[i] : ℝ) := by nlinarith
      have hpow1 : (L[i] : ℝ) * (L[i + 1] : ℝ) ≤ (L[i] : ℝ) ^ 3 := by
        rw [show (L[i] : ℝ) ^ 3 = (L[i] : ℝ) * ((L[i] : ℝ) * (L[i] : ℝ)) by ring]
        nlinarith
      have hE3 : (L[i] : ℝ) ^ 3 ≤ (E L[i]) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hEi 3
      have hpow : (L[i] : ℝ) * (L[i + 1] : ℝ) ≤ (E L[i]) ^ 3 := hpow1.trans hE3
      rw [hprod, Nat.cast_mul, Nat.cast_mul, mul_assoc]
      have hmul : ((L.take i).prod : ℝ) * ((L[i] : ℝ) * (L[i + 1] : ℝ)) ≤
          ((L.take i).map E).prod * (E L[i]) ^ 3 :=
        mul_le_mul (hE_take i) hpow (mul_nonneg (Nat.cast_nonneg _) hge_i1) (htake_nn i)
      exact (lt_of_le_of_lt hmul hcond).le

private lemma riBoxUpperSet_mem_iff {D : ℝ} (hD : 1 ≤ D) {E : ℕ → ℝ}
    (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p) {z d : ℕ} :
    d ∈ riBoxUpperSet D E z ↔
      Squarefree d ∧ (∀ p ∈ d.primeFactors, p < z) ∧ riBoxUpperList D E (riDescPrimes d) := by
  simp only [riBoxUpperSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hsq, hsm, hup⟩ ↦ ⟨⟨Nat.pos_of_ne_zero hsq.ne_zero, ?_⟩, hsq, hsm, hup⟩⟩
  apply Nat.le_floor
  by_cases hd1 : d = 1
  · simpa [hd1] using hD
  · have hne : riDescPrimes d ≠ [] := by
      intro hem
      have h1 : d = 1 := by simpa [hem] using (riDescPrimes_prod_eq' hsq).symm
      exact hd1 h1
    have hge : ∀ x ∈ riDescPrimes d, 2 ≤ x := fun x hx ↦
      (Nat.prime_of_mem_primeFactors (mem_riDescPrimes'.mp hx)).two_le
    have hE' : ∀ x ∈ riDescPrimes d, (x : ℝ) ≤ E x := fun x hx ↦ hE_ge x (by have := hge x hx; omega)
    have hlt := riBoxUpperList_prod_lt (riDescPrimes_pairwise' d) hge hE' hup hne
    rw [riDescPrimes_prod_eq' hsq] at hlt
    exact hlt.le

private lemma riBoxLowerSet_mem_iff {D : ℝ} (hD : 1 ≤ D) {E : ℕ → ℝ}
    (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z d : ℕ} (hzD : ∀ p ∈ z.primesBelow, (p : ℝ) ≤ D) :
    d ∈ riBoxLowerSet D E z ↔
      Squarefree d ∧ (∀ p ∈ d.primeFactors, p < z) ∧ riBoxLowerList D E (riDescPrimes d) := by
  simp only [riBoxLowerSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hsq, hsm, hlo⟩ ↦ ⟨⟨Nat.pos_of_ne_zero hsq.ne_zero, ?_⟩, hsq, hsm, hlo⟩⟩
  apply Nat.le_floor
  by_cases hd1 : d = 1
  · simpa [hd1] using hD
  · have hne : riDescPrimes d ≠ [] := by
      intro hem
      have h1 : d = 1 := by simpa [hem] using (riDescPrimes_prod_eq' hsq).symm
      exact hd1 h1
    have hge : ∀ x ∈ riDescPrimes d, 2 ≤ x := fun x hx ↦
      (Nat.prime_of_mem_primeFactors (mem_riDescPrimes'.mp hx)).two_le
    have hE' : ∀ x ∈ riDescPrimes d, (x : ℝ) ≤ E x := fun x hx ↦ hE_ge x (by have := hge x hx; omega)
    have hfirst : ∀ x ∈ riDescPrimes d, (x : ℝ) ≤ D := fun x hx ↦ by
      have hxpf := mem_riDescPrimes'.mp hx
      exact hzD x (Nat.mem_primesBelow.mpr ⟨hsm x hxpf, Nat.prime_of_mem_primeFactors hxpf⟩)
    have hle := riBoxLowerList_prod_le (riDescPrimes_pairwise' d) hge hE' hfirst hlo hne
    rwa [riDescPrimes_prod_eq' hsq] at hle

private lemma divisors_split_maxPrime' {g p g' : ℕ} (hg : Squarefree g)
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

private lemma moebius_mul_prime_of_not_dvd' {p d' : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ d') :
    ArithmeticFunction.moebius (p * d') = - ArithmeticFunction.moebius d' := by
  have hcop : Nat.Coprime p d' := hp.coprime_iff_not_dvd.mpr hndvd
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    ArithmeticFunction.moebius_apply_prime hp]
  ring

open Classical in
private lemma riBox_buchstab_sign_inequalities_aux {E : ℕ → ℝ}
    (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p) :
    ∀ (k : ℕ) {D : ℝ}, 0 < D → ∀ {g : ℕ}, Squarefree g → g.primeFactors.card ≤ k →
      (∑ d ∈ g.divisors.filter (fun d ↦ riBoxLowerList D E (riDescPrimes d)),
          (ArithmeticFunction.moebius d : ℝ)) ≤ (if g = 1 then (1 : ℝ) else 0) ∧
      (if g = 1 then (1 : ℝ) else 0) ≤
        (∑ d ∈ g.divisors.filter (fun d ↦ riBoxUpperList D E (riDescPrimes d)),
          (ArithmeticFunction.moebius d : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro D hD g hg hk
    have hcard : g.primeFactors.card = 0 := Nat.le_zero.mp hk
    have hg1 : g = 1 := by
      rw [← Nat.prod_primeFactors_of_squarefree hg, Finset.card_eq_zero.mp hcard, Finset.prod_empty]
    subst hg1
    have hlow : (Finset.filter (fun d ↦ riBoxLowerList D E (riDescPrimes d)) (Nat.divisors 1)) = {1} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_one, ne_eq, one_ne_zero,
        not_false_eq_true, and_true, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, riDescPrimes_one']; exact riBoxLowerList_nil D E⟩⟩
    have hup : (Finset.filter (fun d ↦ riBoxUpperList D E (riDescPrimes d)) (Nat.divisors 1)) = {1} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_one, ne_eq, one_ne_zero,
        not_false_eq_true, and_true, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, riDescPrimes_one']; exact riBoxUpperList_nil D E⟩⟩
    rw [hlow, hup]
    simp
  | succ k ih =>
    intro D hD g hg hk
    by_cases hg1 : g = 1
    · subst hg1
      have hlow : (Finset.filter (fun d ↦ riBoxLowerList D E (riDescPrimes d)) (Nat.divisors 1)) = {1} := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_one, ne_eq, one_ne_zero,
          not_false_eq_true, and_true, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, riDescPrimes_one']; exact riBoxLowerList_nil D E⟩⟩
      have hup : (Finset.filter (fun d ↦ riBoxUpperList D E (riDescPrimes d)) (Nat.divisors 1)) = {1} := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_one, ne_eq, one_ne_zero,
          not_false_eq_true, and_true, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, riDescPrimes_one']; exact riBoxUpperList_nil D E⟩⟩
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
      have hEp_pos : 0 < E p := lt_of_lt_of_le (Nat.cast_pos.mpr hp.pos) (hE_ge p hp.one_le)
      have hDp_pos : 0 < D / E p := div_pos hD hEp_pos
      obtain ⟨hlow_g', hup_g'⟩ := ih hD hg' hk'
      obtain ⟨hlow_Dp, hup_Dp⟩ := ih hDp_pos hg' hk'
      obtain ⟨hdiv_eq, hdiv_disj⟩ := divisors_split_maxPrime' hg hp hg_eq hp_not_dvd
      have h_sub_prop : ∀ d' ∈ g'.divisors,
          Squarefree d' ∧ ¬ p ∣ d' ∧ riDescPrimes (p * d') = p :: riDescPrimes d' := by
        intro d' hd'
        have hd'_dvd : d' ∣ g' := (Nat.mem_divisors.mp hd').1
        have hd'_sq : Squarefree d' := hg'.squarefree_of_dvd hd'_dvd
        have hd'_ndvd : ¬ p ∣ d' := fun h ↦ hp_not_dvd (h.trans hd'_dvd)
        have hd'_max : ∀ q ∈ d'.primeFactors, q < p := fun q hq ↦
          hmax q (Nat.primeFactors_mono hd'_dvd hg'.ne_zero hq)
        exact ⟨hd'_sq, hd'_ndvd, riDescPrimes_cons' hp hd'_sq hd'_max⟩
      have h_low_eq :
          (∑ d ∈ g.divisors.filter (fun d ↦ riBoxLowerList D E (riDescPrimes d)),
              (ArithmeticFunction.moebius d : ℝ)) =
            (∑ d ∈ g'.divisors.filter (fun d ↦ riBoxLowerList D E (riDescPrimes d)),
              (ArithmeticFunction.moebius d : ℝ)) -
            (∑ d' ∈ g'.divisors.filter (fun d' ↦ riBoxUpperList (D / E p) E (riDescPrimes d')),
              (ArithmeticFunction.moebius d' : ℝ)) := by
        have hf_split :
            g.divisors.filter (fun d ↦ riBoxLowerList D E (riDescPrimes d)) =
              g'.divisors.filter (fun d ↦ riBoxLowerList D E (riDescPrimes d)) ∪
              (g'.divisors.filter (fun d' ↦ riBoxUpperList (D / E p) E (riDescPrimes d'))).image (p * ·) := by
          rw [hdiv_eq, Finset.filter_union]
          congr 1
          ext d
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨d', hd', rfl⟩, hlo⟩
            refine ⟨d', ⟨hd', ?_⟩, rfl⟩
            obtain ⟨_, _, hdesc⟩ := h_sub_prop d' hd'
            rw [hdesc, riBoxLowerList_cons hEp_pos] at hlo
            exact hlo
          · rintro ⟨d', ⟨hd', hup'⟩, rfl⟩
            refine ⟨⟨d', hd', rfl⟩, ?_⟩
            obtain ⟨_, _, hdesc⟩ := h_sub_prop d' hd'
            rw [hdesc, riBoxLowerList_cons hEp_pos]
            exact hup'
        have hdisj' : Disjoint
            (g'.divisors.filter (fun d ↦ riBoxLowerList D E (riDescPrimes d)))
            ((g'.divisors.filter (fun d' ↦ riBoxUpperList (D / E p) E (riDescPrimes d'))).image (p * ·)) := by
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
          simp [moebius_mul_prime_of_not_dvd' hp hd'_ndvd]
        · intro a _ b _ hab
          exact mul_left_cancel₀ hp.ne_zero hab
      have h_up_eq :
          (∑ d ∈ g.divisors.filter (fun d ↦ riBoxUpperList D E (riDescPrimes d)),
              (ArithmeticFunction.moebius d : ℝ)) =
            (∑ d ∈ g'.divisors.filter (fun d ↦ riBoxUpperList D E (riDescPrimes d)),
              (ArithmeticFunction.moebius d : ℝ)) -
            (if (E p) ^ 3 < D then
              ∑ d' ∈ g'.divisors.filter (fun d' ↦ riBoxLowerList (D / E p) E (riDescPrimes d')),
                (ArithmeticFunction.moebius d' : ℝ)
            else 0) := by
        by_cases hp3 : (E p) ^ 3 < D
        · rw [ite_eq_left hp3]
          have hf_split :
              g.divisors.filter (fun d ↦ riBoxUpperList D E (riDescPrimes d)) =
                g'.divisors.filter (fun d ↦ riBoxUpperList D E (riDescPrimes d)) ∪
                (g'.divisors.filter (fun d' ↦ riBoxLowerList (D / E p) E (riDescPrimes d'))).image (p * ·) := by
            rw [hdiv_eq, Finset.filter_union]
            congr 1
            ext d
            simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨d', hd', rfl⟩, hup⟩
              refine ⟨d', ⟨hd', ?_⟩, rfl⟩
              obtain ⟨_, _, hdesc⟩ := h_sub_prop d' hd'
              rw [hdesc, riBoxUpperList_cons hEp_pos] at hup
              exact hup.2
            · rintro ⟨d', ⟨hd', hlo'⟩, rfl⟩
              refine ⟨⟨d', hd', rfl⟩, ?_⟩
              obtain ⟨_, _, hdesc⟩ := h_sub_prop d' hd'
              rw [hdesc, riBoxUpperList_cons hEp_pos]
              exact ⟨hp3, hlo'⟩
          have hdisj' : Disjoint
              (g'.divisors.filter (fun d ↦ riBoxUpperList D E (riDescPrimes d)))
              ((g'.divisors.filter (fun d' ↦ riBoxLowerList (D / E p) E (riDescPrimes d'))).image (p * ·)) := by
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
            simp [moebius_mul_prime_of_not_dvd' hp hd'_ndvd]
          · intro a _ b _ hab
            exact mul_left_cancel₀ hp.ne_zero hab
        · simp only [hp3, ↓reduceIte, sub_zero]
          congr 1
          rw [hdiv_eq, Finset.filter_union]
          have hempty : (g'.divisors.image (p * ·)).filter (fun d ↦ riBoxUpperList D E (riDescPrimes d)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro d hd hup
            rw [Finset.mem_image] at hd
            obtain ⟨d', hd', rfl⟩ := hd
            obtain ⟨_, _, hdesc⟩ := h_sub_prop d' hd'
            rw [hdesc, riBoxUpperList_cons hEp_pos] at hup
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

private lemma riBox_buchstab_sign_inequalities {D : ℝ} (hD : 1 ≤ D) {E : ℕ → ℝ}
    (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p) {z g : ℕ}
    (hzD : ∀ p ∈ z.primesBelow, (p : ℝ) ≤ D)
    (hg : Squarefree g) (hg_smooth : ∀ p ∈ g.primeFactors, p < z) :
    (∑ d ∈ (riBoxLowerSet D E z).filter (· ∣ g), (ArithmeticFunction.moebius d : ℝ)) ≤
        (if g = 1 then (1 : ℝ) else 0) ∧
    (if g = 1 then (1 : ℝ) else 0) ≤
        (∑ d ∈ (riBoxUpperSet D E z).filter (· ∣ g), (ArithmeticFunction.moebius d : ℝ)) := by
  classical
  have hlow_eq :
      (riBoxLowerSet D E z).filter (· ∣ g) =
        g.divisors.filter (fun d ↦ riBoxLowerList D E (riDescPrimes d)) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, riBoxLowerSet_mem_iff hD hE_ge hzD]
    constructor
    · rintro ⟨⟨_, _, hlo⟩, hdvd⟩
      exact ⟨⟨hdvd, hg.ne_zero⟩, hlo⟩
    · rintro ⟨⟨hdvd, _⟩, hlo⟩
      refine ⟨⟨hg.squarefree_of_dvd hdvd, ?_, hlo⟩, hdvd⟩
      intro p hp
      exact hg_smooth p (Nat.primeFactors_mono hdvd hg.ne_zero hp)
  have hup_eq :
      (riBoxUpperSet D E z).filter (· ∣ g) =
        g.divisors.filter (fun d ↦ riBoxUpperList D E (riDescPrimes d)) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, riBoxUpperSet_mem_iff hD hE_ge]
    constructor
    · rintro ⟨⟨_, _, hup⟩, hdvd⟩
      exact ⟨⟨hdvd, hg.ne_zero⟩, hup⟩
    · rintro ⟨⟨hdvd, _⟩, hup⟩
      refine ⟨⟨hg.squarefree_of_dvd hdvd, ?_, hup⟩, hdvd⟩
      intro p hp
      exact hg_smooth p (Nat.primeFactors_mono hdvd hg.ne_zero hp)
  rw [hlow_eq, hup_eq]
  exact riBox_buchstab_sign_inequalities_aux hE_ge g.primeFactors.card
    (lt_of_lt_of_le zero_lt_one hD) hg le_rfl

/-- **A2_04a.1 (Box-Majorized Rosser–Iwaniec Sieve Bounds & Exact Buchstab Recursion)**:
For any prime majorant `E : ℕ → ℝ` (`∀ p ≥ 1, (p : ℝ) ≤ E p`), `1 ≤ D`, and `z : ℕ` with
`(∀ p < z, 1 ≤ p → E p ≤ D)` (in particular `(z : ℝ) ≤ D`):
1. Combinatorial lower/upper sieve bounds hold on every finite `A : Finset ℕ` (`∀ m ∈ A, 0 < m`).
2. `riBoxMainUpper` and `riBoxMainLower` satisfy the exact coupled Buchstab recursions with `E p`. -/
theorem riBox_siftedCount_bounds_and_recursion {D : ℝ} (hD : 1 ≤ D) {E : ℕ → ℝ}
    (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z : ℕ} (hzE : ∀ p ∈ z.primesBelow, E p ≤ D) :
    (∀ (A : Finset ℕ), (∀ m ∈ A, 0 < m) →
      (∑ d ∈ riBoxLowerSet D E z,
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)) ≤
        ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)).card : ℝ) ∧
      ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)).card : ℝ) ≤
        (∑ d ∈ riBoxUpperSet D E z,
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ))) ∧
    (∀ {z₀ : ℕ}, 2 ≤ z₀ → z₀ ≤ z →
      riBoxMainUpper D E z = riBoxMainUpper D E z₀ -
        ∑ p ∈ (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ (E p) ^ 3 < D),
          (1 / (p : ℝ)) * riBoxMainLower (D / E p) E p ∧
      riBoxMainLower D E z = riBoxMainLower D E z₀ -
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (1 / (p : ℝ)) * riBoxMainUpper (D / E p) E p) := by
  have hzD : ∀ p ∈ z.primesBelow, (p : ℝ) ≤ D := fun p hp ↦
    le_trans (hE_ge p (Nat.mem_primesBelow.mp hp).2.one_le) (hzE p hp)
  constructor
  · intro A hA
    set P := ∏ p ∈ z.primesBelow, p
    have hP_prime : ∀ p ∈ z.primesBelow, p.Prime := fun p hp ↦ (Nat.mem_primesBelow.mp hp).2
    have hP_pf : P.primeFactors = z.primesBelow := Nat.primeFactors_prod hP_prime
    have hP_sq : Squarefree P := by
      have h := Nat.squarefree_prod_primeFactors P
      rwa [hP_pf] at h
    have hd_dvd_P_of_low : ∀ d ∈ riBoxLowerSet D E z, d ∣ P := by
      intro d hd
      rw [riBoxLowerSet_mem_iff hD hE_ge hzD] at hd
      rw [← Nat.prod_primeFactors_of_squarefree hd.1]
      exact Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦
        Nat.mem_primesBelow.mpr ⟨hd.2.1 p hp, Nat.prime_of_mem_primeFactors hp⟩
    have hd_dvd_P_of_up : ∀ d ∈ riBoxUpperSet D E z, d ∣ P := by
      intro d hd
      rw [riBoxUpperSet_mem_iff hD hE_ge] at hd
      rw [← Nat.prod_primeFactors_of_squarefree hd.1]
      exact Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦
        Nat.mem_primesBelow.mpr ⟨hd.2.1 p hp, Nat.prime_of_mem_primeFactors hp⟩
    have hg_iff : ∀ m ∈ A, (∀ p ∈ z.primesBelow, ¬ p ∣ m) ↔ Nat.gcd m P = 1 := by
      intro m hm
      constructor
      · intro h
        by_contra hne
        have _ : 0 < Nat.gcd m P := Nat.gcd_pos_of_pos_left P (hA m hm)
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
        (∑ d ∈ (riBoxLowerSet D E z).filter (· ∣ Nat.gcd m P), (ArithmeticFunction.moebius d : ℝ)) ≤
          (if Nat.gcd m P = 1 then (1 : ℝ) else 0) ∧
        (if Nat.gcd m P = 1 then (1 : ℝ) else 0) ≤
          (∑ d ∈ (riBoxUpperSet D E z).filter (· ∣ Nat.gcd m P), (ArithmeticFunction.moebius d : ℝ)) := by
      intro m _
      refine riBox_buchstab_sign_inequalities hD hE_ge hzD (Squarefree.gcd_right m hP_sq) fun p hp ↦ ?_
      have hpP : p ∈ P.primeFactors :=
        Nat.primeFactors_mono (Nat.gcd_dvd_right m P) hP_sq.ne_zero hp
      rw [hP_pf, Nat.mem_primesBelow] at hpP
      exact hpP.1
    have hlow_sum :
        (∑ d ∈ riBoxLowerSet D E z,
            (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)) =
          ∑ m ∈ A, ∑ d ∈ (riBoxLowerSet D E z).filter (· ∣ Nat.gcd m P),
            (ArithmeticFunction.moebius d : ℝ) := by
      calc ∑ d ∈ riBoxLowerSet D E z,
            (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)
        _ = ∑ d ∈ riBoxLowerSet D E z, ∑ m ∈ A,
            (if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
        _ = ∑ m ∈ A, ∑ d ∈ riBoxLowerSet D E z,
            (if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) := Finset.sum_comm
        _ = ∑ m ∈ A, ∑ d ∈ (riBoxLowerSet D E z).filter (· ∣ Nat.gcd m P),
            (ArithmeticFunction.moebius d : ℝ) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext d
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro hd
          exact ⟨fun hdm ↦ Nat.dvd_gcd hdm (hd_dvd_P_of_low d hd), fun hdg ↦ hdg.trans (Nat.gcd_dvd_left m P)⟩
    have hup_sum :
        (∑ d ∈ riBoxUpperSet D E z,
            (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)) =
          ∑ m ∈ A, ∑ d ∈ (riBoxUpperSet D E z).filter (· ∣ Nat.gcd m P),
            (ArithmeticFunction.moebius d : ℝ) := by
      calc ∑ d ∈ riBoxUpperSet D E z,
            (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)
        _ = ∑ d ∈ riBoxUpperSet D E z, ∑ m ∈ A,
            (if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
        _ = ∑ m ∈ A, ∑ d ∈ riBoxUpperSet D E z,
            (if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) := Finset.sum_comm
        _ = ∑ m ∈ A, ∑ d ∈ (riBoxUpperSet D E z).filter (· ∣ Nat.gcd m P),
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
  · intro z₀ hz₀ hz
    have hz₀D : ∀ p ∈ z₀.primesBelow, (p : ℝ) ≤ D := fun p hp ↦
      hzD p (Nat.mem_primesBelow.mpr ⟨lt_of_lt_of_le (Nat.mem_primesBelow.mp hp).1 hz,
        (Nat.mem_primesBelow.mp hp).2⟩)
    have hsub_up : riBoxUpperSet D E z₀ ⊆ riBoxUpperSet D E z := by
      intro d hd
      rw [riBoxUpperSet_mem_iff hD hE_ge] at hd ⊢
      exact ⟨hd.1, fun p hp ↦ lt_of_lt_of_le (hd.2.1 p hp) hz, hd.2.2⟩
    have hsub_low : riBoxLowerSet D E z₀ ⊆ riBoxLowerSet D E z := by
      intro d hd
      rw [riBoxLowerSet_mem_iff hD hE_ge hz₀D] at hd
      rw [riBoxLowerSet_mem_iff hD hE_ge hzD]
      exact ⟨hd.1, fun p hp ↦ lt_of_lt_of_le (hd.2.1 p hp) hz, hd.2.2⟩
    constructor
    · set S := (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ (E p) ^ 3 < D)
      set T : ℕ → Finset ℕ := fun p ↦ riBoxLowerSet (D / E p) E p
      have hp_facts : ∀ p ∈ S, p.Prime ∧ z₀ ≤ p ∧ p < z ∧ (E p) ^ 3 < D ∧
          0 < E p ∧ (1 : ℝ) ≤ D / E p ∧ ∀ q ∈ p.primesBelow, (q : ℝ) ≤ D / E p := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow] at hp
        have hp_prime : p.Prime := hp.1.1.2
        have hp_lt_z : p < z := hp.1.1.1
        have hp_ge_z₀ : z₀ ≤ p := by
          by_contra hlt
          exact hp.1.2 ⟨lt_of_not_ge hlt, hp_prime⟩
        have hp3 : (E p) ^ 3 < D := hp.2
        have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        have hEp_ge : (p : ℝ) ≤ E p := hE_ge p hp_prime.one_le
        have hEp_pos : 0 < E p := by linarith
        have hEp_sq_le_cube : (E p) * (E p) ≤ (E p) ^ 3 := by nlinarith
        have hEp_le_Dp : E p ≤ D / E p := (le_div_iff₀ hEp_pos).mpr (hEp_sq_le_cube.trans hp3.le)
        have h1_Dp : (1 : ℝ) ≤ D / E p := by linarith
        have hq_Dp : ∀ q ∈ p.primesBelow, (q : ℝ) ≤ D / E p := fun q hq ↦ by
          have hqp : (q : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (Nat.mem_primesBelow.mp hq).1.le
          exact le_trans hqp (le_trans hEp_ge hEp_le_Dp)
        exact ⟨hp_prime, hp_ge_z₀, hp_lt_z, hp3, hEp_pos, h1_Dp, hq_Dp⟩
      have hdisj : Set.PairwiseDisjoint (S : Set ℕ) (fun p ↦ (T p).image (p * ·)) := by
        intro p₁ hp₁ p₂ hp₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro d hd₁ hd₂
        rw [Finset.mem_image] at hd₁ hd₂
        obtain ⟨d₁, hd₁_mem, rfl⟩ := hd₁
        obtain ⟨d₂, hd₂_mem, heq⟩ := hd₂
        obtain ⟨hp₁_prime, _, _, _, _, h1_Dp₁, hp₁_le⟩ := hp_facts p₁ hp₁
        obtain ⟨hp₂_prime, _, _, _, _, h1_Dp₂, hp₂_le⟩ := hp_facts p₂ hp₂
        rw [riBoxLowerSet_mem_iff h1_Dp₁ hE_ge hp₁_le] at hd₁_mem
        rw [riBoxLowerSet_mem_iff h1_Dp₂ hE_ge hp₂_le] at hd₂_mem
        have hp₂_dvd : p₂ ∣ p₁ * d₁ := ⟨d₂, heq.symm⟩
        have hp₂_ndvd_p₁ : ¬ p₂ ∣ p₁ := fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp₂_prime hp₁_prime).mp h).symm
        have hp₂_dvd_d₁ : p₂ ∣ d₁ := (hp₂_prime.coprime_iff_not_dvd.mpr hp₂_ndvd_p₁).dvd_of_dvd_mul_left hp₂_dvd
        have hp₂_lt_p₁ : p₂ < p₁ := hd₁_mem.2.1 p₂ (Nat.mem_primeFactors.mpr ⟨hp₂_prime, hp₂_dvd_d₁, hd₁_mem.1.ne_zero⟩)
        have hp₁_dvd : p₁ ∣ p₂ * d₂ := ⟨d₁, heq⟩
        have hp₁_ndvd_p₂ : ¬ p₁ ∣ p₂ := fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp₁_prime hp₂_prime).mp h)
        have hp₁_dvd_d₂ : p₁ ∣ d₂ := (hp₁_prime.coprime_iff_not_dvd.mpr hp₁_ndvd_p₂).dvd_of_dvd_mul_left hp₁_dvd
        have hp₁_lt_p₂ : p₁ < p₂ := hd₂_mem.2.1 p₁ (Nat.mem_primeFactors.mpr ⟨hp₁_prime, hp₁_dvd_d₂, hd₂_mem.1.ne_zero⟩)
        omega
      have hbi : S.biUnion (fun p ↦ (T p).image (p * ·)) = riBoxUpperSet D E z \ riBoxUpperSet D E z₀ := by
        ext d
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff, riBoxUpperSet_mem_iff hD hE_ge]
        constructor
        · rintro ⟨p, hp, d', hd', rfl⟩
          obtain ⟨hp_prime, hp_ge_z₀, hp_lt_z, hp3, hEp_pos, h1_Dp, hp_le_Dp⟩ := hp_facts p hp
          rw [riBoxLowerSet_mem_iff h1_Dp hE_ge hp_le_Dp] at hd'
          have hp_not_mem : p ∉ d'.primeFactors := fun h ↦ lt_irrefl p (hd'.2.1 p h)
          have hcop : Nat.Coprime p d' := hp_prime.coprime_iff_not_dvd.mpr
            fun h ↦ hp_not_mem (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hd'.1.ne_zero⟩)
          have hsq : Squarefree (p * d') := (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, hd'.1⟩
          have hpf : (p * d').primeFactors = insert p d'.primeFactors := by
            rw [Nat.primeFactors_mul hp_prime.ne_zero hd'.1.ne_zero, hp_prime.primeFactors,
              Finset.singleton_union]
          refine ⟨⟨hsq, fun q hq ↦ ?_, ?_⟩, ?_⟩
          · rw [hpf, Finset.mem_insert] at hq
            rcases hq with rfl | hq'
            · exact hp_lt_z
            · exact lt_trans (hd'.2.1 q hq') hp_lt_z
          · rw [riDescPrimes_cons' hp_prime hd'.1 hd'.2.1, riBoxUpperList_cons hEp_pos]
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
          have hEp_pos : 0 < E p :=
            lt_of_lt_of_le (Nat.cast_pos.mpr hp_prime.pos) (hE_ge p hp_prime.one_le)
          have hdesc : riDescPrimes d = p :: riDescPrimes d' := by
            rw [hd_eq]; exact riDescPrimes_cons' hp_prime hd'_sq hd'_max
          rw [hdesc, riBoxUpperList_cons hEp_pos] at hup
          have hp_in_S : p ∈ S := by
            rw [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow]
            exact ⟨⟨⟨hp_lt_z, hp_prime⟩, fun h ↦ absurd h.1 (not_lt.mpr hp_ge_z₀)⟩, hup.1⟩
          obtain ⟨_, _, _, _, _, h1_Dp, hp_le_Dp⟩ := hp_facts p hp_in_S
          refine ⟨p, hp_in_S, d', ?_, hd_eq.symm⟩
          rw [riBoxLowerSet_mem_iff h1_Dp hE_ge hp_le_Dp]
          exact ⟨hd'_sq, hd'_max, hup.2⟩
      have hsum_diff :
          ∑ d ∈ riBoxUpperSet D E z \ riBoxUpperSet D E z₀, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) =
            - ∑ p ∈ S, (1 / (p : ℝ)) * riBoxMainLower (D / E p) E p := by
        rw [← hbi, Finset.sum_biUnion hdisj, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        obtain ⟨hp_prime, _, _, _, _, h1_Dp, hp_le_Dp⟩ := hp_facts p hp
        rw [Finset.sum_image]
        · rw [riBoxMainLower, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun d' hd' ↦ ?_
          rw [riBoxLowerSet_mem_iff h1_Dp hE_ge hp_le_Dp] at hd'
          have hp_not_dvd : ¬ p ∣ d' := fun h ↦
            lt_irrefl p (hd'.2.1 p (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hd'.1.ne_zero⟩))
          rw [moebius_mul_prime_of_not_dvd' hp_prime hp_not_dvd, Int.cast_neg, Nat.cast_mul]
          ring
        · intro a _ b _ hab
          exact mul_left_cancel₀ hp_prime.ne_zero hab
      have hsplit := Finset.sum_sdiff hsub_up (f := fun d ↦ (ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
      change ∑ d ∈ riBoxUpperSet D E z \ riBoxUpperSet D E z₀, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) +
        riBoxMainUpper D E z₀ = riBoxMainUpper D E z at hsplit
      rw [← hsplit, hsum_diff]
      ring
    · set S := z.primesBelow \ z₀.primesBelow
      set T : ℕ → Finset ℕ := fun p ↦ riBoxUpperSet (D / E p) E p
      have hp_facts : ∀ p ∈ S, p.Prime ∧ z₀ ≤ p ∧ p < z ∧ 0 < E p ∧ (1 : ℝ) ≤ D / E p := by
        intro p hp
        rw [Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow] at hp
        have hp_prime : p.Prime := hp.1.2
        have hp_lt_z : p < z := hp.1.1
        have hp_ge_z₀ : z₀ ≤ p := by
          by_contra hlt
          exact hp.2 ⟨lt_of_not_ge hlt, hp_prime⟩
        have hEp_pos : 0 < E p :=
          lt_of_lt_of_le (Nat.cast_pos.mpr hp_prime.pos) (hE_ge p hp_prime.one_le)
        have hEp_le_D : E p ≤ D := hzE p (Nat.mem_primesBelow.mpr ⟨hp_lt_z, hp_prime⟩)
        have h1_Dp : (1 : ℝ) ≤ D / E p := (le_div_iff₀ hEp_pos).mpr (by simpa using hEp_le_D)
        exact ⟨hp_prime, hp_ge_z₀, hp_lt_z, hEp_pos, h1_Dp⟩
      have hdisj : Set.PairwiseDisjoint (S : Set ℕ) (fun p ↦ (T p).image (p * ·)) := by
        intro p₁ hp₁ p₂ hp₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro d hd₁ hd₂
        rw [Finset.mem_image] at hd₁ hd₂
        obtain ⟨d₁, hd₁_mem, rfl⟩ := hd₁
        obtain ⟨d₂, hd₂_mem, heq⟩ := hd₂
        obtain ⟨hp₁_prime, _, _, _, h1_Dp₁⟩ := hp_facts p₁ hp₁
        obtain ⟨hp₂_prime, _, _, _, h1_Dp₂⟩ := hp_facts p₂ hp₂
        rw [riBoxUpperSet_mem_iff h1_Dp₁ hE_ge] at hd₁_mem
        rw [riBoxUpperSet_mem_iff h1_Dp₂ hE_ge] at hd₂_mem
        have hp₂_dvd : p₂ ∣ p₁ * d₁ := ⟨d₂, heq.symm⟩
        have hp₂_ndvd_p₁ : ¬ p₂ ∣ p₁ := fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp₂_prime hp₁_prime).mp h).symm
        have hp₂_dvd_d₁ : p₂ ∣ d₁ := (hp₂_prime.coprime_iff_not_dvd.mpr hp₂_ndvd_p₁).dvd_of_dvd_mul_left hp₂_dvd
        have hp₂_lt_p₁ : p₂ < p₁ := hd₁_mem.2.1 p₂ (Nat.mem_primeFactors.mpr ⟨hp₂_prime, hp₂_dvd_d₁, hd₁_mem.1.ne_zero⟩)
        have hp₁_dvd : p₁ ∣ p₂ * d₂ := ⟨d₁, heq⟩
        have hp₁_ndvd_p₂ : ¬ p₁ ∣ p₂ := fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp₁_prime hp₂_prime).mp h)
        have hp₁_dvd_d₂ : p₁ ∣ d₂ := (hp₁_prime.coprime_iff_not_dvd.mpr hp₁_ndvd_p₂).dvd_of_dvd_mul_left hp₁_dvd
        have hp₁_lt_p₂ : p₁ < p₂ := hd₂_mem.2.1 p₁ (Nat.mem_primeFactors.mpr ⟨hp₁_prime, hp₁_dvd_d₂, hd₂_mem.1.ne_zero⟩)
        omega
      have hbi : S.biUnion (fun p ↦ (T p).image (p * ·)) = riBoxLowerSet D E z \ riBoxLowerSet D E z₀ := by
        ext d
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff,
          riBoxLowerSet_mem_iff hD hE_ge hzD, riBoxLowerSet_mem_iff hD hE_ge hz₀D]
        constructor
        · rintro ⟨p, hp, d', hd', rfl⟩
          obtain ⟨hp_prime, hp_ge_z₀, hp_lt_z, hEp_pos, h1_Dp⟩ := hp_facts p hp
          rw [riBoxUpperSet_mem_iff h1_Dp hE_ge] at hd'
          have hp_not_mem : p ∉ d'.primeFactors := fun h ↦ lt_irrefl p (hd'.2.1 p h)
          have hcop : Nat.Coprime p d' := hp_prime.coprime_iff_not_dvd.mpr
            fun h ↦ hp_not_mem (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hd'.1.ne_zero⟩)
          have hsq : Squarefree (p * d') := (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, hd'.1⟩
          have hpf : (p * d').primeFactors = insert p d'.primeFactors := by
            rw [Nat.primeFactors_mul hp_prime.ne_zero hd'.1.ne_zero, hp_prime.primeFactors,
              Finset.singleton_union]
          refine ⟨⟨hsq, fun q hq ↦ ?_, ?_⟩, ?_⟩
          · rw [hpf, Finset.mem_insert] at hq
            rcases hq with rfl | hq'
            · exact hp_lt_z
            · exact lt_trans (hd'.2.1 q hq') hp_lt_z
          · rw [riDescPrimes_cons' hp_prime hd'.1 hd'.2.1, riBoxLowerList_cons hEp_pos]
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
          have hEp_pos : 0 < E p :=
            lt_of_lt_of_le (Nat.cast_pos.mpr hp_prime.pos) (hE_ge p hp_prime.one_le)
          have hdesc : riDescPrimes d = p :: riDescPrimes d' := by
            rw [hd_eq]; exact riDescPrimes_cons' hp_prime hd'_sq hd'_max
          rw [hdesc, riBoxLowerList_cons hEp_pos] at hlo
          have hp_in_S : p ∈ S := by
            rw [Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow]
            exact ⟨⟨hp_lt_z, hp_prime⟩, fun h ↦ absurd h.1 (not_lt.mpr hp_ge_z₀)⟩
          obtain ⟨_, _, _, _, h1_Dp⟩ := hp_facts p hp_in_S
          refine ⟨p, hp_in_S, d', ?_, hd_eq.symm⟩
          rw [riBoxUpperSet_mem_iff h1_Dp hE_ge]
          exact ⟨hd'_sq, hd'_max, hlo⟩
      have hsum_diff :
          ∑ d ∈ riBoxLowerSet D E z \ riBoxLowerSet D E z₀, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) =
            - ∑ p ∈ S, (1 / (p : ℝ)) * riBoxMainUpper (D / E p) E p := by
        rw [← hbi, Finset.sum_biUnion hdisj, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        obtain ⟨hp_prime, _, _, _, h1_Dp⟩ := hp_facts p hp
        rw [Finset.sum_image]
        · rw [riBoxMainUpper, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun d' hd' ↦ ?_
          rw [riBoxUpperSet_mem_iff h1_Dp hE_ge] at hd'
          have hp_not_dvd : ¬ p ∣ d' := fun h ↦
            lt_irrefl p (hd'.2.1 p (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hd'.1.ne_zero⟩))
          rw [moebius_mul_prime_of_not_dvd' hp_prime hp_not_dvd, Int.cast_neg, Nat.cast_mul]
          ring
        · intro a _ b _ hab
          exact mul_left_cancel₀ hp_prime.ne_zero hab
      have hsplit := Finset.sum_sdiff hsub_low (f := fun d ↦ (ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
      change ∑ d ∈ riBoxLowerSet D E z \ riBoxLowerSet D E z₀, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) +
        riBoxMainLower D E z₀ = riBoxMainLower D E z at hsplit
      rw [← hsplit, hsum_diff]
      ring

/-! ### Internal Helpers for `A2_04a.2` (Greedy Well-Factorable Box-Tuple Factorization) -/

private lemma riBox_implies_sq_lt {T : List ℕ} (hT : T.Pairwise (· ≥ ·))
    {B : ℕ → ℝ} (hB_mono : Monotone B) (hB_ge : ∀ j : ℕ, 1 ≤ B j) {D : ℝ}
    (hri : (∀ i : ℕ, (hi : i < T.length) → i % 2 = 0 →
              ((T.take i).map B).prod * (B (T[i]'hi)) ^ 3 < D) ∨
           ((∀ j ∈ T, (B j) ^ 2 < D) ∧
            ∀ i : ℕ, (hi : i < T.length) → i % 2 = 1 →
              ((T.take i).map B).prod * (B (T[i]'hi)) ^ 3 < D)) :
    ∀ i : ℕ, (hi : i < T.length) →
      ((T.take i).map B).prod * (B (T[i]'hi)) ^ 2 < D := by
  intro i hi
  have htake_nn : ∀ m, 0 ≤ ((T.take m).map B).prod := fun m ↦
    list_map_prod_nonneg fun x _ ↦ le_trans zero_le_one (hB_ge x)
  have htake_succ_B : ∀ k (hk : k < T.length),
      ((T.take (k + 1)).map B).prod = ((T.take k).map B).prod * B (T[k]'hk) := by
    intro k hk
    rw [List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton]
  rcases hri with hup | ⟨hsq_all, hlo⟩
  · by_cases heven : i % 2 = 0
    · have hcond := hup i hi heven
      have h1 : 1 ≤ B (T[i]'hi) := hB_ge (T[i]'hi)
      have hpow : (B (T[i]'hi)) ^ 2 ≤ (B (T[i]'hi)) ^ 3 := by nlinarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow (htake_nn i)) hcond
    · have hi_pos : 1 ≤ i := by omega
      set k := i - 1
      have hk : k < T.length := by omega
      have hcond := hup k hk (by omega)
      have htake : ((T.take i).map B).prod = ((T.take k).map B).prod * B (T[k]'hk) := by
        have : i = k + 1 := by omega
        rw [this, htake_succ_B k hk]
      have hle : B (T[i]'hi) ≤ B (T[k]'hk) :=
        hB_mono ((List.pairwise_iff_getElem.mp hT) k i hk hi (by omega))
      have hnn_i : 0 ≤ B (T[i]'hi) := le_trans zero_le_one (hB_ge _)
      have hnn_k : 0 ≤ B (T[k]'hk) := le_trans zero_le_one (hB_ge _)
      have hsq_le : (B (T[i]'hi)) ^ 2 ≤ (B (T[k]'hk)) ^ 2 := by nlinarith
      have hpow : B (T[k]'hk) * (B (T[i]'hi)) ^ 2 ≤ (B (T[k]'hk)) ^ 3 := by nlinarith
      rw [htake, mul_assoc]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow (htake_nn k)) hcond
  · by_cases hi0 : i = 0
    · subst hi0
      simpa using hsq_all (T[0]'hi) (List.getElem_mem hi)
    · by_cases hodd : i % 2 = 1
      · have hcond := hlo i hi hodd
        have h1 : 1 ≤ B (T[i]'hi) := hB_ge (T[i]'hi)
        have hpow : (B (T[i]'hi)) ^ 2 ≤ (B (T[i]'hi)) ^ 3 := by nlinarith
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow (htake_nn i)) hcond
      · have hi_pos : 1 ≤ i := by omega
        set k := i - 1
        have hk : k < T.length := by omega
        have hcond := hlo k hk (by omega)
        have htake : ((T.take i).map B).prod = ((T.take k).map B).prod * B (T[k]'hk) := by
          have : i = k + 1 := by omega
          rw [this, htake_succ_B k hk]
        have hle : B (T[i]'hi) ≤ B (T[k]'hk) :=
          hB_mono ((List.pairwise_iff_getElem.mp hT) k i hk hi (by omega))
        have hnn_i : 0 ≤ B (T[i]'hi) := le_trans zero_le_one (hB_ge _)
        have hnn_k : 0 ≤ B (T[k]'hk) := le_trans zero_le_one (hB_ge _)
        have hsq_le : (B (T[i]'hi)) ^ 2 ≤ (B (T[k]'hk)) ^ 2 := by nlinarith
        have hpow : B (T[k]'hk) * (B (T[i]'hi)) ^ 2 ≤ (B (T[k]'hk)) ^ 3 := by nlinarith
        rw [htake, mul_assoc]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow (htake_nn k)) hcond

private lemma greedy_sublist_partition (T : List ℕ) {B : ℕ → ℝ} (hB_ge : ∀ j : ℕ, 1 ≤ B j)
    {D M₀ R₀ : ℝ} (hM₀ : 1 ≤ M₀) (hR₀ : 1 ≤ R₀) (hMR : M₀ * R₀ = D)
    (hsq : ∀ i : ℕ, (hi : i < T.length) → ((T.take i).map B).prod * (B (T[i]'hi)) ^ 2 < D) :
    ∃ T_A T_B : List ℕ,
      List.Sublist T_A T ∧ List.Sublist T_B T ∧
      ((T_A : Multiset ℕ) + (T_B : Multiset ℕ)) = (T : Multiset ℕ) ∧
      (T_A.map B).prod ≤ M₀ ∧ (T_B.map B).prod ≤ R₀ := by
  have hprefix : ∀ i : ℕ, i ≤ T.length →
      ∃ A B_list : List ℕ,
        List.Sublist A (T.take i) ∧ List.Sublist B_list (T.take i) ∧
        ((A : Multiset ℕ) + (B_list : Multiset ℕ)) = ((T.take i : List ℕ) : Multiset ℕ) ∧
        1 ≤ (A.map B).prod ∧ (A.map B).prod ≤ M₀ ∧
        1 ≤ (B_list.map B).prod ∧ (B_list.map B).prod ≤ R₀ := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨[], [], by simp, by simp, by simp, by simp, by simpa using hM₀,
        by simp, by simpa using hR₀⟩
    | succ i ih =>
      intro hi_le
      have hi : i < T.length := Nat.lt_of_succ_le hi_le
      obtain ⟨A, B_list, hA_sub, hB_sub, hms, hA1, hAM, hB1, hBR⟩ := ih hi.le
      set x := T[i]'hi
      have hx1 : 1 ≤ B x := hB_ge x
      have htake_list : T.take (i + 1) = T.take i ++ [x] := List.take_succ_eq_append_getElem hi
      have hAB_prod : (A.map B).prod * (B_list.map B).prod = ((T.take i).map B).prod := by
        have hms_map : ((A : Multiset ℕ).map B) + ((B_list : Multiset ℕ).map B) =
            (((T.take i : List ℕ) : Multiset ℕ).map B) := by
          rw [← Multiset.map_add, hms]
        have hprod := congr_arg Multiset.prod hms_map
        simpa [Multiset.prod_add] using hprod
      by_cases hfit : (A.map B).prod * B x ≤ M₀
      · refine ⟨A ++ [x], B_list, ?_, ?_, ?_, ?_, ?_, hB1, hBR⟩
        · rw [htake_list]
          exact hA_sub.append (List.Sublist.refl [x])
        · rw [htake_list]
          exact hB_sub.trans (List.sublist_append_left (T.take i) [x])
        · rw [htake_list, ← Multiset.coe_add, ← Multiset.coe_add, ← hms]
          abel
        · rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
          nlinarith
        · rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
          exact hfit
      · push Not at hfit
        have hxB : (B_list.map B).prod * B x ≤ R₀ := by
          by_contra hbig
          push Not at hbig
          have hM₀_pos : 0 < M₀ := by linarith
          have hmul : M₀ * R₀ < ((A.map B).prod * B x) * ((B_list.map B).prod * B x) :=
            mul_lt_mul'' hfit hbig hM₀_pos.le (by nlinarith)
          have hsq_i := hsq i hi
          have heq : ((A.map B).prod * B x) * ((B_list.map B).prod * B x) =
              ((T.take i).map B).prod * (B x) ^ 2 := by
            rw [← hAB_prod]; ring
          linarith
        refine ⟨A, B_list ++ [x], ?_, ?_, ?_, hA1, hAM, ?_, ?_⟩
        · rw [htake_list]
          exact hA_sub.trans (List.sublist_append_left (T.take i) [x])
        · rw [htake_list]
          exact hB_sub.append (List.Sublist.refl [x])
        · rw [htake_list, ← Multiset.coe_add, ← Multiset.coe_add, ← hms]
          abel
        · rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
          nlinarith
        · rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
          exact hxB
  obtain ⟨T_A, T_B, hA_sub, hB_sub, hms, _, hAM, _, hBR⟩ := hprefix T.length le_rfl
  rw [List.take_of_length_le le_rfl] at hA_sub hB_sub hms
  exact ⟨T_A, T_B, hA_sub, hB_sub, hms, hAM, hBR⟩

private lemma finset_count_map_eq_card_filter {α β : Type*} [DecidableEq β]
    (s : Finset α) (idx : α → β) (j : β) :
    (s.1.map idx).count j = (s.filter (fun p ↦ idx p = j)).card := by
  classical
  have hms : ∀ m : Multiset α,
      (m.map idx).count j = (m.filter (fun p ↦ idx p = j)).card := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      rw [Multiset.map_cons, Multiset.filter_cons]
      by_cases hja : idx a = j
      · simp [hja, Multiset.count_cons_self, ih]
      · simp [hja, Multiset.count_cons_of_ne (Ne.symm hja), ih]
  simpa only [Finset.card_def, Finset.filter_val] using hms s.1

private lemma riDescPrimes_map_count_eq {d : ℕ} (idx : ℕ → ℕ) (j : ℕ) :
    ((riDescPrimes d).map idx).count j = (d.primeFactors.filter (fun p ↦ idx p = j)).card := by
  have hms : (((riDescPrimes d).map idx : List ℕ) : Multiset ℕ) = d.primeFactors.val.map idx := by
    rw [← Multiset.map_coe, riDescPrimes, Finset.sort_eq]
  rw [← Multiset.coe_count, hms, finset_count_map_eq_card_filter]

private lemma boxTupleSet_prod_le {N : ℕ} {idx : ℕ → ℕ} {T' : List ℕ}
    {B : ℕ → ℝ} (hidx_le : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ B (idx p))
    {K : ℝ} (hK : (T'.map B).prod ≤ K) {m : ℕ} (hm : m ∈ boxTupleSet N idx T') :
    (m : ℝ) ≤ K := by
  simp only [boxTupleSet, Finset.mem_filter, Finset.mem_Icc] at hm
  rcases hm with ⟨_, hm_sq, hm_map⟩
  have hm_prod : m = (riDescPrimes m).prod := (riDescPrimes_prod_eq' hm_sq).symm
  have hle : ((riDescPrimes m).prod : ℝ) ≤ ((riDescPrimes m).map (fun p ↦ B (idx p))).prod :=
    list_prod_le_map fun p hp ↦ hidx_le p (Nat.prime_of_mem_primeFactors (mem_riDescPrimes'.mp hp)).one_le
  have hcomp : (riDescPrimes m).map (fun p ↦ B (idx p)) = ((riDescPrimes m).map idx).map B := by
    rw [List.map_map]; rfl
  rw [hcomp, hm_map] at hle
  rw [hm_prod]
  exact le_trans hle hK

/-- **A2_04a.2 (Greedy Well-Factorable Box-Tuple Bilinear Decomposition)**:
For any descending list `T : List ℕ` of box indices, monotone box upper bounds `B : ℕ → ℝ`
(`∀ j, 1 ≤ B j`), `0 < D`, `1 ≤ M₀`, `1 ≤ R₀` with `M₀ * R₀ = D`, and box assignment `idx : ℕ → ℕ`
with `Monotone idx` and `∀ p ≥ 1, (p : ℝ) ≤ B (idx p)`:
if `T` satisfies the box-level upper condition (or lower condition + `∀ j ∈ T, (B j)^2 < D`),
then there exist descending sublists `T_A, T_B : List ℕ` and an integer multiplicity `c ≥ 1`
such that `(T_A.map B).prod ≤ M₀`, `(T_B.map B).prod ≤ R₀`, and for every `N ≥ ⌊D⌋₊` and every
function `f : ℕ → ℝ`:
`(c : ℝ) * ∑ d ∈ boxTupleSet N idx T, f d = ∑ m ∈ boxTupleSet N idx T_A, ∑ r ∈ (boxTupleSet N idx T_B).filter (Nat.Coprime m ·), f (m * r)`
and every `m ∈ boxTupleSet N idx T_A` satisfies `(m : ℝ) ≤ M₀` and every `r ∈ boxTupleSet N idx T_B`
satisfies `(r : ℝ) ≤ R₀`! -/
theorem riBox_tuple_bilinear_factorization {T : List ℕ} (hT : T.Pairwise (· ≥ ·))
    {B : ℕ → ℝ} (hB_mono : Monotone B) (hB_ge : ∀ j : ℕ, 1 ≤ B j)
    {D M₀ R₀ : ℝ} (hD : 0 < D) (hM₀ : 1 ≤ M₀) (hR₀ : 1 ≤ R₀) (hMR : M₀ * R₀ = D)
    (hri : (∀ i : ℕ, (hi : i < T.length) → i % 2 = 0 →
              ((T.take i).map B).prod * (B (T[i]'hi)) ^ 3 < D) ∨
           ((∀ j ∈ T, (B j) ^ 2 < D) ∧
            ∀ i : ℕ, (hi : i < T.length) → i % 2 = 1 →
              ((T.take i).map B).prod * (B (T[i]'hi)) ^ 3 < D))
    {idx : ℕ → ℕ} (hidx_mono : Monotone idx) (hidx_le : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ B (idx p)) :
    ∃ (T_A T_B : List ℕ) (c : ℕ),
      T_A.Pairwise (· ≥ ·) ∧ T_B.Pairwise (· ≥ ·) ∧ 1 ≤ c ∧
      (T_A.map B).prod ≤ M₀ ∧ (T_B.map B).prod ≤ R₀ ∧
      (∀ N : ℕ, ⌊D⌋₊ ≤ N →
        (∀ m ∈ boxTupleSet N idx T_A, (m : ℝ) ≤ M₀) ∧
        (∀ r ∈ boxTupleSet N idx T_B, (r : ℝ) ≤ R₀) ∧
        (∀ f : ℕ → ℝ,
          (c : ℝ) * ∑ d ∈ boxTupleSet N idx T, f d =
            ∑ m ∈ boxTupleSet N idx T_A,
              ∑ r ∈ (boxTupleSet N idx T_B).filter (Nat.Coprime m ·), f (m * r))) := by
  have _ := hD
  have hsq := riBox_implies_sq_lt hT hB_mono hB_ge hri
  obtain ⟨T_A, T_B, hA_sub, hB_sub, hms, hAM, hBR⟩ :=
    greedy_sublist_partition T hB_ge hM₀ hR₀ hMR hsq
  have hTA_pair : T_A.Pairwise (· ≥ ·) := hT.sublist hA_sub
  have hTB_pair : T_B.Pairwise (· ≥ ·) := hT.sublist hB_sub
  set c : ℕ := ∏ j ∈ T.toFinset, (T.count j).choose (T_A.count j)
  have hcount_add : ∀ j : ℕ, T_A.count j + T_B.count j = T.count j := fun j ↦ by
    have h := congr_arg (Multiset.count j) hms
    simpa [Multiset.count_add] using h
  have hc_pos : 1 ≤ c := by
    refine Finset.prod_pos fun j _ ↦ Nat.choose_pos ?_
    have := hcount_add j
    omega
  refine ⟨T_A, T_B, c, hTA_pair, hTB_pair, hc_pos, hAM, hBR, ?_⟩
  intro N hN
  have hm_le : ∀ m ∈ boxTupleSet N idx T_A, (m : ℝ) ≤ M₀ := fun m hm ↦
    boxTupleSet_prod_le hidx_le hAM hm
  have hr_le : ∀ r ∈ boxTupleSet N idx T_B, (r : ℝ) ≤ R₀ := fun r hr ↦
    boxTupleSet_prod_le hidx_le hBR hr
  refine ⟨hm_le, hr_le, ?_⟩
  intro f
  let S_pairs : Finset (ℕ × ℕ) :=
    (boxTupleSet N idx T_A ×ˢ boxTupleSet N idx T_B).filter (fun p ↦ Nat.Coprime p.1 p.2)
  have hRHS_eq :
      ∑ m ∈ boxTupleSet N idx T_A,
        ∑ r ∈ (boxTupleSet N idx T_B).filter (Nat.Coprime m ·), f (m * r) =
      ∑ p ∈ S_pairs, f (p.1 * p.2) := by
    symm
    dsimp only [S_pairs]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ ↦ (Finset.sum_filter _ _).symm
  have hmaps : ∀ p ∈ S_pairs, p.1 * p.2 ∈ boxTupleSet N idx T := by
    rintro ⟨m, r⟩ hp
    simp only [S_pairs, Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hm_mem, hr_mem⟩, hcop⟩
    have hm_bound : (m : ℝ) ≤ M₀ := hm_le m hm_mem
    have hr_bound : (r : ℝ) ≤ R₀ := hr_le r hr_mem
    simp only [boxTupleSet, Finset.mem_filter, Finset.mem_Icc] at hm_mem hr_mem ⊢
    rcases hm_mem with ⟨⟨hm1, _⟩, hm_sq, hm_map⟩
    rcases hr_mem with ⟨⟨hr1, _⟩, hr_sq, hr_map⟩
    refine ⟨⟨Nat.mul_pos hm1 hr1, le_trans (Nat.le_floor ?_) hN⟩, ?_, ?_⟩
    · rw [Nat.cast_mul, ← hMR]
      exact mul_le_mul hm_bound hr_bound (Nat.cast_nonneg r) (by linarith)
    · exact (Nat.squarefree_mul hcop).mpr ⟨hm_sq, hr_sq⟩
    · have hms_mr : (((riDescPrimes (m * r)).map idx : List ℕ) : Multiset ℕ) = (T : Multiset ℕ) := by
        rw [← Multiset.map_coe, riDescPrimes, Finset.sort_eq,
          Nat.primeFactors_mul hm_sq.ne_zero hr_sq.ne_zero]
        have hunion : (m.primeFactors ∪ r.primeFactors).val = m.primeFactors.val + r.primeFactors.val := by
          rw [← Finset.disjUnion_eq_union _ _ hcop.disjoint_primeFactors, Finset.disjUnion_val]
        rw [hunion, Multiset.map_add]
        have hm_ms : m.primeFactors.val.map idx = (T_A : Multiset ℕ) := by
          rw [← hm_map, ← Multiset.map_coe, riDescPrimes, Finset.sort_eq]
        have hr_ms : r.primeFactors.val.map idx = (T_B : Multiset ℕ) := by
          rw [← hr_map, ← Multiset.map_coe, riDescPrimes, Finset.sort_eq]
        rw [hm_ms, hr_ms, hms]
      have hperm : List.Perm ((riDescPrimes (m * r)).map idx) T := Multiset.coe_eq_coe.mp hms_mr
      have hpair_mr : ((riDescPrimes (m * r)).map idx).Pairwise (· ≥ ·) :=
        (riDescPrimes_pairwise' (m * r)).map idx (fun {a b} (h : a ≥ b) ↦ (hidx_mono h : idx a ≥ idx b))
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) hpair_mr hT
  have hfib_card : ∀ d ∈ boxTupleSet N idx T,
      (S_pairs.filter (fun p ↦ p.1 * p.2 = d)).card = c := by
    intro d hd
    have hd_orig := hd
    simp only [boxTupleSet, Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd with ⟨⟨hd1, hdN⟩, hd_sq, hd_map⟩
    let P : ℕ → Finset ℕ := fun j ↦ d.primeFactors.filter (fun p ↦ idx p = j)
    let piSet : Finset (∀ j ∈ T.toFinset, Finset ℕ) :=
      T.toFinset.pi (fun j ↦ (P j).powersetCard (T_A.count j))
    have hP_card : ∀ j : ℕ, (P j).card = T.count j := fun j ↦ by
      rw [← riDescPrimes_map_count_eq idx j, hd_map]
    have hpi_card : piSet.card = c := by
      dsimp only [piSet, c]
      rw [Finset.card_pi]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Finset.card_powersetCard, hP_card j]
    rw [← hpi_card]
    refine Finset.card_bij'
      (fun mr _ j _ ↦ mr.1.primeFactors.filter (fun p ↦ idx p = j))
      (fun f _ ↦
        let S := T.toFinset.biUnion (fun j ↦ if hj : j ∈ T.toFinset then f j hj else ∅)
        (S.prod id, (d.primeFactors \ S).prod id))
      ?_ ?_ ?_ ?_
    · rintro ⟨m, r⟩ hmr
      simp only [Finset.mem_filter, S_pairs, Finset.mem_product,
        boxTupleSet, Finset.mem_Icc] at hmr
      rcases hmr with ⟨⟨⟨⟨_, hm_sq, hm_map⟩, _⟩, _⟩, hmr_eq⟩
      rw [Finset.mem_pi]
      intro j _
      rw [Finset.mem_powersetCard]
      constructor
      · intro p hp
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨Nat.primeFactors_mono ⟨r, hmr_eq.symm⟩ hd_sq.ne_zero hp.1, hp.2⟩
      · rw [← riDescPrimes_map_count_eq idx j, hm_map]
    · intro f hf
      rw [Finset.mem_pi] at hf
      dsimp only
      set S := T.toFinset.biUnion (fun j ↦ if hj : j ∈ T.toFinset then f j hj else ∅)
      have hS_sub : S ⊆ d.primeFactors := by
        intro p hp
        rw [Finset.mem_biUnion] at hp
        obtain ⟨j, hj, hpj⟩ := hp
        simp only [hj, ↓reduceDIte] at hpj
        have hp_mem := (Finset.mem_powersetCard.mp (hf j hj)).1 hpj
        exact (Finset.mem_filter.mp hp_mem).1
      have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦
        Nat.prime_of_mem_primeFactors (hS_sub hp)
      have hR_prime : ∀ p ∈ d.primeFactors \ S, p.Prime := fun p hp ↦
        Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
      set m := S.prod id
      set r := (d.primeFactors \ S).prod id
      have hmr_eq : m * r = d := by
        calc m * r = (d.primeFactors \ S).prod id * S.prod id := mul_comm _ _
          _ = d.primeFactors.prod id := Finset.prod_sdiff hS_sub
          _ = d := by simpa [id] using Nat.prod_primeFactors_of_squarefree hd_sq
      have hm_dvd : m ∣ d := ⟨r, hmr_eq.symm⟩
      have hr_dvd : r ∣ d := ⟨m, by rw [mul_comm]; exact hmr_eq.symm⟩
      have hm_sq : Squarefree m := hd_sq.squarefree_of_dvd hm_dvd
      have hr_sq : Squarefree r := hd_sq.squarefree_of_dvd hr_dvd
      have hcop : Nat.Coprime m r := Nat.coprime_of_squarefree_mul (hmr_eq ▸ hd_sq)
      have hm_pf : m.primeFactors = S := Nat.primeFactors_prod hS_prime
      have hr_pf : r.primeFactors = d.primeFactors \ S := Nat.primeFactors_prod hR_prime
      have hS_filter : ∀ j (hj : j ∈ T.toFinset), S.filter (fun p ↦ idx p = j) = f j hj := by
        intro j hj
        ext p
        simp only [Finset.mem_filter, S, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨j', hj', hpj'⟩, hidx⟩
          simp only [hj', ↓reduceDIte] at hpj'
          have hp_P : p ∈ P j' := (Finset.mem_powersetCard.mp (hf j' hj')).1 hpj'
          have : j' = j := by rw [← (Finset.mem_filter.mp hp_P).2, hidx]
          subst this
          exact hpj'
        · intro hpf
          have hp_P : p ∈ P j := (Finset.mem_powersetCard.mp (hf j hj)).1 hpf
          refine ⟨⟨j, hj, by simpa [hj] using hpf⟩, (Finset.mem_filter.mp hp_P).2⟩
      have hm_counts : ∀ j : ℕ, ((riDescPrimes m).map idx).count j = T_A.count j := by
        intro j
        rw [riDescPrimes_map_count_eq, hm_pf]
        by_cases hj : j ∈ T.toFinset
        · rw [hS_filter j hj]
          exact (Finset.mem_powersetCard.mp (hf j hj)).2
        · have hj_not : j ∉ T := by simpa [List.mem_toFinset] using hj
          have hT0 : T.count j = 0 := List.count_eq_zero.mpr hj_not
          have hTA0 : T_A.count j = 0 := by have := hcount_add j; omega
          rw [hTA0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp hidx
          have hp_d : p ∈ d.primeFactors := hS_sub hp
          have hp_mem_ri : idx p ∈ (riDescPrimes d).map idx :=
            List.mem_map.mpr ⟨p, mem_riDescPrimes'.mpr hp_d, rfl⟩
          rw [hd_map, hidx] at hp_mem_ri
          exact hj_not hp_mem_ri
      have hm_ms : (((riDescPrimes m).map idx : List ℕ) : Multiset ℕ) = (T_A : Multiset ℕ) := by
        ext j
        simpa [Multiset.coe_count] using hm_counts j
      have hm_map : (riDescPrimes m).map idx = T_A :=
        (Multiset.coe_eq_coe.mp hm_ms).eq_of_pairwise
          (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
          ((riDescPrimes_pairwise' m).map idx (fun {a b} (h : a ≥ b) ↦ (hidx_mono h : idx a ≥ idx b)))
          hTA_pair
      have hr_ms : (((riDescPrimes r).map idx : List ℕ) : Multiset ℕ) = (T_B : Multiset ℕ) := by
        have hunion : (m.primeFactors ∪ r.primeFactors).val = m.primeFactors.val + r.primeFactors.val := by
          rw [← Finset.disjUnion_eq_union _ _ hcop.disjoint_primeFactors, Finset.disjUnion_val]
        have hadd_mr : (((riDescPrimes m).map idx : List ℕ) : Multiset ℕ) +
            (((riDescPrimes r).map idx : List ℕ) : Multiset ℕ) = (T : Multiset ℕ) := by
          simp_rw [← Multiset.map_coe, riDescPrimes, Finset.sort_eq]
          rw [← Multiset.map_add, ← hunion,
            ← Nat.primeFactors_mul hm_sq.ne_zero hr_sq.ne_zero, hmr_eq, ← hd_map,
            ← Multiset.map_coe, riDescPrimes, Finset.sort_eq]
        rw [hm_ms, ← hms] at hadd_mr
        exact add_left_cancel hadd_mr
      have hr_map : (riDescPrimes r).map idx = T_B :=
        (Multiset.coe_eq_coe.mp hr_ms).eq_of_pairwise
          (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
          ((riDescPrimes_pairwise' r).map idx (fun {a b} (h : a ≥ b) ↦ (hidx_mono h : idx a ≥ idx b)))
          hTB_pair
      simp only [Finset.mem_filter, S_pairs, Finset.mem_product, boxTupleSet, Finset.mem_Icc]
      refine ⟨⟨⟨⟨⟨Nat.pos_of_ne_zero hm_sq.ne_zero, le_trans (Nat.le_of_dvd hd1 hm_dvd) hdN⟩,
          hm_sq, hm_map⟩,
        ⟨⟨Nat.pos_of_ne_zero hr_sq.ne_zero, le_trans (Nat.le_of_dvd hd1 hr_dvd) hdN⟩,
          hr_sq, hr_map⟩⟩, hcop⟩, hmr_eq⟩
    · rintro ⟨m, r⟩ hmr
      simp only [Finset.mem_filter, S_pairs, Finset.mem_product,
        boxTupleSet, Finset.mem_Icc] at hmr
      rcases hmr with ⟨⟨⟨⟨_, hm_sq, _⟩, ⟨_, hr_sq, _⟩⟩, _⟩, hmr_eq⟩
      set S := T.toFinset.biUnion
        (fun j ↦ if hj : j ∈ T.toFinset then m.primeFactors.filter (fun p ↦ idx p = j) else ∅)
      have hS_eq : S = m.primeFactors := by
        ext p
        simp only [S, Finset.mem_biUnion]
        constructor
        · rintro ⟨j, hj, hpj⟩
          simp only [hj, ↓reduceDIte, Finset.mem_filter] at hpj
          exact hpj.1
        · intro hp
          have hp_d : p ∈ d.primeFactors := Nat.primeFactors_mono ⟨r, hmr_eq.symm⟩ hd_sq.ne_zero hp
          have hidx_mem : idx p ∈ T.toFinset := by
            rw [List.mem_toFinset, ← hd_map]
            exact List.mem_map.mpr ⟨p, mem_riDescPrimes'.mpr hp_d, rfl⟩
          refine ⟨idx p, hidx_mem, ?_⟩
          simp only [hidx_mem, ↓reduceDIte]
          exact Finset.mem_filter.mpr ⟨hp, rfl⟩
      have hm_eq : S.prod id = m := by
        rw [hS_eq]
        simpa [id] using Nat.prod_primeFactors_of_squarefree hm_sq
      have hr_eq : (d.primeFactors \ S).prod id = r := by
        have hS_sub : S ⊆ d.primeFactors := by
          rw [hS_eq]; exact Nat.primeFactors_mono ⟨r, hmr_eq.symm⟩ hd_sq.ne_zero
        have hmul : S.prod id * (d.primeFactors \ S).prod id = d := by
          calc S.prod id * (d.primeFactors \ S).prod id =
                (d.primeFactors \ S).prod id * S.prod id := mul_comm _ _
            _ = d.primeFactors.prod id := Finset.prod_sdiff hS_sub
            _ = d := by simpa [id] using Nat.prod_primeFactors_of_squarefree hd_sq
        have hmul' : m * (d.primeFactors \ S).prod id = m * r := by
          calc m * (d.primeFactors \ S).prod id = S.prod id * (d.primeFactors \ S).prod id := by rw [hm_eq]
            _ = d := hmul
            _ = m * r := hmr_eq.symm
        exact mul_left_cancel₀ hm_sq.ne_zero hmul'
      exact Prod.ext hm_eq hr_eq
    · intro f hf
      rw [Finset.mem_pi] at hf
      funext j hj
      dsimp only
      set S := T.toFinset.biUnion (fun j ↦ if hj : j ∈ T.toFinset then f j hj else ∅)
      have hS_sub : S ⊆ d.primeFactors := by
        intro p hp
        rw [Finset.mem_biUnion] at hp
        obtain ⟨j', hj', hpj'⟩ := hp
        simp only [hj', ↓reduceDIte] at hpj'
        exact (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hf j' hj')).1 hpj')).1
      have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦
        Nat.prime_of_mem_primeFactors (hS_sub hp)
      have hS_pf : (S.prod id).primeFactors = S := Nat.primeFactors_prod hS_prime
      rw [hS_pf]
      ext p
      simp only [Finset.mem_filter, S, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨j', hj', hpj'⟩, hidx⟩
        simp only [hj', ↓reduceDIte] at hpj'
        have hp_P : p ∈ P j' := (Finset.mem_powersetCard.mp (hf j' hj')).1 hpj'
        have : j' = j := by rw [← (Finset.mem_filter.mp hp_P).2, hidx]
        subst this
        exact hpj'
      · intro hpf
        have hp_P : p ∈ P j := (Finset.mem_powersetCard.mp (hf j hj)).1 hpf
        refine ⟨⟨j, hj, by simpa [hj] using hpf⟩, (Finset.mem_filter.mp hp_P).2⟩
  rw [hRHS_eq]
  calc (c : ℝ) * ∑ d ∈ boxTupleSet N idx T, f d
    _ = ∑ d ∈ boxTupleSet N idx T, (c : ℝ) * f d := by rw [Finset.mul_sum]
    _ = ∑ d ∈ boxTupleSet N idx T, ∑ _ ∈ S_pairs.filter (fun p ↦ p.1 * p.2 = d), f d := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul, hfib_card d hd]
    _ = ∑ p ∈ S_pairs, f (p.1 * p.2) :=
          Finset.sum_fiberwise_of_maps_to' hmaps f

/-! ### Internal Helpers for `A2_04a.3` (Non-Coprime Squarefree Decoupling Error) -/

private lemma sum_Ico_recip_sq_le (z₀ n : ℕ) (hz₀ : 2 ≤ z₀) :
    ∑ k ∈ Finset.Ico z₀ (z₀ + n), (1 / ((k : ℝ) ^ 2)) ≤ 1 / ((z₀ : ℝ) - 1) := by
  have htel :
      ∑ k ∈ Finset.Ico z₀ (z₀ + n), (1 / ((k : ℝ) * ((k : ℝ) - 1))) =
        1 / ((z₀ : ℝ) - 1) - 1 / (((z₀ + n : ℕ) : ℝ) - 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
      have hk2 : (2 : ℝ) ≤ ((z₀ + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ z₀ + n)
      have hk0 : ((z₀ + n : ℕ) : ℝ) ≠ 0 := by linarith
      have hk1 : ((z₀ + n : ℕ) : ℝ) - 1 ≠ 0 := by linarith
      have hsucc : (((z₀ + n + 1 : ℕ) : ℝ) - 1) = ((z₀ + n : ℕ) : ℝ) := by
        push_cast; ring
      rw [hsucc]
      field_simp [hk0, hk1]
      ring
  have hle :
      ∑ k ∈ Finset.Ico z₀ (z₀ + n), (1 / ((k : ℝ) ^ 2)) ≤
        ∑ k ∈ Finset.Ico z₀ (z₀ + n), (1 / ((k : ℝ) * ((k : ℝ) - 1))) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    have hpos : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    have hle_mul : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le hpos hle_mul
  have hsub_nonneg : 0 ≤ 1 / (((z₀ + n : ℕ) : ℝ) - 1) := by
    have hz₀_real : (2 : ℝ) ≤ ((z₀ + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ z₀ + n)
    have : 0 < ((z₀ + n : ℕ) : ℝ) - 1 := by linarith
    exact div_nonneg zero_le_one this.le
  linarith

private lemma sum_primes_sdiff_recip_sq_le (z₀ z : ℕ) (hz₀ : 2 ≤ z₀) :
    ∑ p ∈ z.primesBelow \ z₀.primesBelow, (1 / ((p : ℝ) ^ 2)) ≤ 2 / (z₀ : ℝ) := by
  have hz₀_real : (2 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast hz₀
  have h2z₀ : 1 / ((z₀ : ℝ) - 1) ≤ 2 / (z₀ : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  by_cases hz : z₀ ≤ z
  · have hsub : z.primesBelow \ z₀.primesBelow ⊆ Finset.Ico z₀ (z₀ + (z - z₀)) := by
      intro p hp
      rw [Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow] at hp
      have hp_ge : z₀ ≤ p := by
        by_contra hlt
        exact hp.2 ⟨lt_of_not_ge hlt, hp.1.2⟩
      rw [Finset.mem_Ico]
      exact ⟨hp_ge, by omega⟩
    have hsum_le :
        ∑ p ∈ z.primesBelow \ z₀.primesBelow, (1 / ((p : ℝ) ^ 2)) ≤
          ∑ k ∈ Finset.Ico z₀ (z₀ + (z - z₀)), (1 / ((k : ℝ) ^ 2)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    exact hsum_le.trans ((sum_Ico_recip_sq_le z₀ (z - z₀) hz₀).trans h2z₀)
  · have hem : z.primesBelow \ z₀.primesBelow = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      intro p hp
      exact Nat.mem_primesBelow.mpr ⟨lt_of_lt_of_le (Nat.mem_primesBelow.mp hp).1 (by omega),
        (Nat.mem_primesBelow.mp hp).2⟩
    rw [hem, Finset.sum_empty]
    positivity

/-- **A2_04a.3 (Non-Coprime Squarefree Bilinear Decoupling Error Bounds)**:
For any finite sets `S_m, S_r` of squarefree `z₀`-rough `z`-smooth integers in `[1, D_bound]`
(`2 ≤ z₀ ≤ z`), any `A : Finset ℕ` of positive integers, and `0 ≤ H`:
1. The non-coprime actual-count sum is bounded by `∑_{n ∈ A, ∃ p ∈ [z₀, z), p² ∣ n} (τ(n))²`.
2. The non-coprime `H / (m * r)` main-term sum is bounded by `(2 * H / z₀) * (∑_{k=1}^{D_bound} 1/k)²`. -/
theorem noncoprime_bilinear_sqf_error_bound (A S_m S_r : Finset ℕ)
    {z₀ z D_bound : ℕ} {H : ℝ}
    (hA : ∀ n ∈ A, 1 ≤ n) (hz₀ : 2 ≤ z₀) (hH : 0 ≤ H)
    (hSm : ∀ m ∈ S_m, 1 ≤ m ∧ m ≤ D_bound ∧ Squarefree m ∧ ∀ p ∈ m.primeFactors, z₀ ≤ p ∧ p < z)
    (hSr : ∀ r ∈ S_r, 1 ≤ r ∧ r ≤ D_bound ∧ Squarefree r ∧ ∀ p ∈ r.primeFactors, z₀ ≤ p ∧ p < z) :
    (∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
        ((A.filter (fun n ↦ m * r ∣ n)).card : ℝ) ≤
      ∑ n ∈ A.filter (fun n ↦ ∃ p ∈ z.primesBelow \ z₀.primesBelow, p ^ 2 ∣ n),
        ((n.divisors.card : ℝ) ^ 2)) ∧
    (∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r),
        H / ((m * r : ℕ) : ℝ) ≤
      (2 * H / (z₀ : ℝ)) * (∑ k ∈ Finset.Icc 1 D_bound, (1 / (k : ℝ))) ^ 2) := by
  let S_pairs : Finset (ℕ × ℕ) := (S_m ×ˢ S_r).filter (fun q ↦ ¬ Nat.Coprime q.1 q.2)
  have hS_rewrite : ∀ g : ℕ → ℕ → ℝ,
      (∑ m ∈ S_m, ∑ r ∈ S_r.filter (fun r ↦ ¬ Nat.Coprime m r), g m r) =
        ∑ q ∈ S_pairs, g q.1 q.2 := by
    intro g
    symm
    dsimp only [S_pairs]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_filter]
  have hnoncop_prime : ∀ q ∈ S_pairs,
      ∃ p ∈ z.primesBelow \ z₀.primesBelow, p ∣ q.1 ∧ p ∣ q.2 := by
    rintro ⟨m, r⟩ hq
    simp only [S_pairs, Finset.mem_filter, Finset.mem_product] at hq
    rcases hq with ⟨⟨hm, hr⟩, hnc⟩
    obtain ⟨hm1, _, _, hm_pf⟩ := hSm m hm
    set p := (Nat.gcd m r).minFac
    have hp_prime : p.Prime := Nat.minFac_prime hnc
    have hp_dvd : p ∣ Nat.gcd m r := Nat.minFac_dvd _
    have hp_m : p ∣ m := hp_dvd.trans (Nat.gcd_dvd_left m r)
    have hp_r : p ∣ r := hp_dvd.trans (Nat.gcd_dvd_right m r)
    have hp_pf : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_m, by omega⟩
    obtain ⟨hp_ge, hp_lt⟩ := hm_pf p hp_pf
    have hp_mem : p ∈ z.primesBelow \ z₀.primesBelow := by
      rw [Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow]
      exact ⟨⟨hp_lt, hp_prime⟩, fun h ↦ absurd h.1 (not_lt.mpr hp_ge)⟩
    exact ⟨p, hp_mem, hp_m, hp_r⟩
  constructor
  · rw [hS_rewrite]
    have hswap :
        (∑ q ∈ S_pairs, ((A.filter (fun n ↦ q.1 * q.2 ∣ n)).card : ℝ)) =
          ∑ n ∈ A, ((S_pairs.filter (fun q ↦ q.1 * q.2 ∣ n)).card : ℝ) := by
      calc ∑ q ∈ S_pairs, ((A.filter (fun n ↦ q.1 * q.2 ∣ n)).card : ℝ)
        _ = ∑ q ∈ S_pairs, ∑ n ∈ A, (if q.1 * q.2 ∣ n then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp
        _ = ∑ n ∈ A, ∑ q ∈ S_pairs, (if q.1 * q.2 ∣ n then (1 : ℝ) else 0) := Finset.sum_comm
        _ = ∑ n ∈ A, ((S_pairs.filter (fun q ↦ q.1 * q.2 ∣ n)).card : ℝ) := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> simp
    rw [hswap]
    let A_bad := A.filter (fun n ↦ ∃ p ∈ z.primesBelow \ z₀.primesBelow, p ^ 2 ∣ n)
    have hfilt :
        ∑ n ∈ A, ((S_pairs.filter (fun q ↦ q.1 * q.2 ∣ n)).card : ℝ) =
          ∑ n ∈ A_bad, ((S_pairs.filter (fun q ↦ q.1 * q.2 ∣ n)).card : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ A) fun n hnA hn_not ↦ ?_
      by_contra hn_zero
      apply hn_not
      dsimp only [A_bad]
      rw [Finset.mem_filter]
      refine ⟨hnA, ?_⟩
      have hne : (S_pairs.filter (fun q ↦ q.1 * q.2 ∣ n)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hem
        apply hn_zero
        simp [hem]
      obtain ⟨q, hq⟩ := hne
      rw [Finset.mem_filter] at hq
      obtain ⟨p, hp_mem, hpm, hpr⟩ := hnoncop_prime q hq.1
      refine ⟨p, hp_mem, ?_⟩
      rw [sq]
      exact (mul_dvd_mul hpm hpr).trans hq.2
    rw [hfilt]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn1 : 1 ≤ n := hA n (Finset.mem_filter.mp hn).1
    have hsub : S_pairs.filter (fun q ↦ q.1 * q.2 ∣ n) ⊆ n.divisors ×ˢ n.divisors := by
      rintro ⟨m, r⟩ hq
      rw [Finset.mem_filter] at hq
      rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
      exact ⟨⟨(dvd_mul_right m r).trans hq.2, by omega⟩, ⟨(dvd_mul_left r m).trans hq.2, by omega⟩⟩
    have hcard_le : (S_pairs.filter (fun q ↦ q.1 * q.2 ∣ n)).card ≤ n.divisors.card ^ 2 := by
      calc (S_pairs.filter (fun q ↦ q.1 * q.2 ∣ n)).card
        _ ≤ (n.divisors ×ˢ n.divisors).card := Finset.card_le_card hsub
        _ = n.divisors.card ^ 2 := by rw [Finset.card_product, sq]
    exact_mod_cast hcard_le
  · rw [hS_rewrite]
    let P := z.primesBelow \ z₀.primesBelow
    have h_union :
        ∑ q ∈ S_pairs, H / ((q.1 * q.2 : ℕ) : ℝ) ≤
          ∑ q ∈ S_pairs, ∑ p ∈ P, (if p ∣ q.1 ∧ p ∣ q.2 then H / ((q.1 * q.2 : ℕ) : ℝ) else 0) := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      obtain ⟨p, hp_mem, hpm, hpr⟩ := hnoncop_prime q hq
      have hterm_nn : 0 ≤ H / ((q.1 * q.2 : ℕ) : ℝ) := div_nonneg hH (Nat.cast_nonneg _)
      calc H / ((q.1 * q.2 : ℕ) : ℝ)
        _ = (if p ∣ q.1 ∧ p ∣ q.2 then H / ((q.1 * q.2 : ℕ) : ℝ) else 0) := by
              rw [ite_eq_left ⟨hpm, hpr⟩]
        _ ≤ ∑ p' ∈ P, (if p' ∣ q.1 ∧ p' ∣ q.2 then H / ((q.1 * q.2 : ℕ) : ℝ) else 0) :=
              Finset.single_le_sum (f := fun p' : ℕ ↦ if p' ∣ q.1 ∧ p' ∣ q.2 then H / ((q.1 * q.2 : ℕ) : ℝ) else 0)
                (fun p' _ ↦ by split_ifs <;> [exact hterm_nn; exact le_rfl]) hp_mem
    have hswap :
        (∑ q ∈ S_pairs, ∑ p ∈ P, (if p ∣ q.1 ∧ p ∣ q.2 then H / ((q.1 * q.2 : ℕ) : ℝ) else 0)) =
          ∑ p ∈ P, ∑ q ∈ S_pairs.filter (fun q ↦ p ∣ q.1 ∧ p ∣ q.2), H / ((q.1 * q.2 : ℕ) : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ (Finset.sum_filter _ _).symm
    have h_per_p : ∀ p ∈ P,
        (∑ q ∈ S_pairs.filter (fun q ↦ p ∣ q.1 ∧ p ∣ q.2), H / ((q.1 * q.2 : ℕ) : ℝ)) ≤
          H * (1 / ((p : ℝ) ^ 2)) * (∑ k ∈ Finset.Icc 1 D_bound, (1 / (k : ℝ))) ^ 2 := by
      intro p hp
      have hp_prime : p.Prime := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2
      let I := Finset.Icc 1 D_bound
      let T_p := S_pairs.filter (fun q ↦ p ∣ q.1 ∧ p ∣ q.2)
      let f_mr : ℕ × ℕ → ℝ := fun mr ↦ H * (1 / ((p : ℝ) ^ 2)) * ((1 / (mr.1 : ℝ)) * (1 / (mr.2 : ℝ)))
      have hrewrite :
          (∑ q ∈ T_p, H / ((q.1 * q.2 : ℕ) : ℝ)) =
            ∑ q ∈ T_p, f_mr (q.1 / p, q.2 / p) := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        obtain ⟨⟨m', hm_eq⟩, ⟨r', hr_eq⟩⟩ := (Finset.mem_filter.mp hq).2
        dsimp only [f_mr]
        rw [hm_eq, hr_eq, Nat.mul_div_cancel_left _ hp_prime.pos,
          Nat.mul_div_cancel_left _ hp_prime.pos]
        push_cast
        ring
      have hinj_on : Set.InjOn (fun q : ℕ × ℕ ↦ (q.1 / p, q.2 / p)) (T_p : Set (ℕ × ℕ)) := by
        rintro ⟨m₁, r₁⟩ hq₁ ⟨m₂, r₂⟩ hq₂ heq
        simp only [Finset.mem_coe, T_p, Finset.mem_filter] at hq₁ hq₂
        rcases Prod.ext_iff.mp heq with ⟨hm_eq, hr_eq⟩
        dsimp only at hm_eq hr_eq
        have hm12 : m₁ = m₂ := by
          rw [← Nat.mul_div_cancel' hq₁.2.1, ← Nat.mul_div_cancel' hq₂.2.1, hm_eq]
        have hr12 : r₁ = r₂ := by
          rw [← Nat.mul_div_cancel' hq₁.2.2, ← Nat.mul_div_cancel' hq₂.2.2, hr_eq]
        exact Prod.ext hm12 hr12
      have hsub_img : T_p.image (fun q : ℕ × ℕ ↦ (q.1 / p, q.2 / p)) ⊆ I ×ˢ I := by
        intro mr hmr
        rw [Finset.mem_image] at hmr
        obtain ⟨⟨m, r⟩, hq, rfl⟩ := hmr
        simp only [T_p, Finset.mem_filter, S_pairs, Finset.mem_product] at hq
        rcases hq with ⟨⟨⟨hm, hr⟩, _⟩, hpm, hpr⟩
        obtain ⟨hm1, hmD, _, _⟩ := hSm m hm
        obtain ⟨hr1, hrD, _, _⟩ := hSr r hr
        obtain ⟨m', rfl⟩ := hpm
        obtain ⟨r', rfl⟩ := hpr
        have hm'_pos : 1 ≤ m' := by
          by_contra h0
          have : m' = 0 := by omega
          subst this; simp at hm1
        have hr'_pos : 1 ≤ r' := by
          by_contra h0
          have : r' = 0 := by omega
          subst this; simp at hr1
        have hm'_le : m' ≤ D_bound := le_trans (Nat.le_mul_of_pos_left m' hp_prime.pos) hmD
        have hr'_le : r' ≤ D_bound := le_trans (Nat.le_mul_of_pos_left r' hp_prime.pos) hrD
        rw [Nat.mul_div_cancel_left _ hp_prime.pos, Nat.mul_div_cancel_left _ hp_prime.pos]
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm'_pos, hm'_le⟩, Finset.mem_Icc.mpr ⟨hr'_pos, hr'_le⟩⟩
      have hinj :
          (∑ q ∈ T_p, H / ((q.1 * q.2 : ℕ) : ℝ)) ≤ ∑ mr ∈ I ×ˢ I, f_mr mr := by
        rw [hrewrite, ← Finset.sum_image (f := f_mr) hinj_on]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ by
          dsimp only [f_mr]
          exact mul_nonneg (mul_nonneg hH (by positivity)) (by positivity)
      have hprod_sum :
          (∑ mr ∈ I ×ˢ I, f_mr mr) =
            H * (1 / ((p : ℝ) ^ 2)) * (∑ k ∈ I, (1 / (k : ℝ))) ^ 2 := by
        dsimp only [f_mr]
        rw [Finset.sum_product]
        dsimp only
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [sq]
        ring
      exact hinj.trans_eq hprod_sum
    have hsum_P :
        (∑ p ∈ P, H * (1 / ((p : ℝ) ^ 2)) * (∑ k ∈ Finset.Icc 1 D_bound, (1 / (k : ℝ))) ^ 2) ≤
          (2 * H / (z₀ : ℝ)) * (∑ k ∈ Finset.Icc 1 D_bound, (1 / (k : ℝ))) ^ 2 := by
      have hfactor :
          (∑ p ∈ P, H * (1 / ((p : ℝ) ^ 2)) * (∑ k ∈ Finset.Icc 1 D_bound, (1 / (k : ℝ))) ^ 2) =
            H * (∑ p ∈ P, (1 / ((p : ℝ) ^ 2))) * (∑ k ∈ Finset.Icc 1 D_bound, (1 / (k : ℝ))) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hfactor]
      have hp_sq_le := sum_primes_sdiff_recip_sq_le z₀ z hz₀
      have hmul1 : H * (∑ p ∈ P, (1 / ((p : ℝ) ^ 2))) ≤ H * (2 / (z₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left hp_sq_le hH
      have hmul2 : H * (2 / (z₀ : ℝ)) = 2 * H / (z₀ : ℝ) := by ring
      rw [hmul2] at hmul1
      exact mul_le_mul_of_nonneg_right hmul1 (sq_nonneg _)
    exact h_union.trans (hswap ▸ (Finset.sum_le_sum h_per_p).trans hsum_P)

end Andrica
