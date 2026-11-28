import Andrica.ExponentialBoxPartition

/-!
# Task `A2_04c2` — Small/Large Prime Product Sieve Split (`z₀`-Smooth × `[z₀, z)`-Rough Box Sieve)

Isolated Neon proof task (`Andrica/Tasks/A2_04c2_SmallLargeDivisorSieveSplit.lean`).
Implements the exact finite product-sieve decomposition for Track A2 `P₂` (`A2_04`), completely
decoupling `z₀`-smooth moduli `d_lo ≤ D_lo` (`riLowerSet / riUpperSet`) from `[z₀, z)`-rough
box-quantized moduli `d_hi` (`riBoxRoughLowerSet / riBoxRoughUpperSet`):

1. `riBoxRough_siftedCount_bounds_and_recursion` (`A2_04c2.1`):
   Restricts `riBoxUpperSet` / `riBoxLowerSet` to `z₀`-rough divisors, proving:
   - exact lower/upper combinatorial bounds for the `[z₀, z)`-rough sifted count on any finite `A`,
   - exact coupled Buchstab recursions for `riBoxRoughMainUpper` and `riBoxRoughMainLower`
     (with base value `1` at `z = z₀`!),
   - exact sandwich `riBoxRoughMainLower ≤ ∏_{z₀ ≤ p < z} (1 - 1/p) ≤ riBoxRoughMainUpper`.
2. `product_sieve_split_bounds` (`A2_04c2.2`):
   Applies the exact 1-line indicator inequality
   `L_a * U_b + U_a * L_b - U_a * U_b ≤ a * b ≤ U_a * U_b`
   (for `a, b ∈ {0, 1}` and `L_a ≤ a ≤ U_a`, `L_b ≤ b ≤ U_b`, noting `0 ≤ U_a, 0 ≤ U_b`) to
   `a = 1_{z₀-rough}(m)` and `b = 1_{[z₀, z)-rough}(m)` (where `Nat.Coprime d_lo d_hi` is automatic!),
   giving exact decoupled product lower and upper sieve bounds for `S(A, z)`.
3. `product_sieve_main_term_factorization` (`A2_04c2.3`):
   Exact algebraic factorization of the product-sieve main terms into `riMainUpper / riMainLower`
   at `(D_lo, z₀)` times `riBoxRoughMainUpper / riBoxRoughMainLower` at `(D_hi, E, z₀, z)`.

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Finset ArithmeticFunction

/-- `z₀`-rough box-majorized Rosser–Iwaniec upper-sieve support set. -/
noncomputable def riBoxRoughUpperSet (D : ℝ) (E : ℕ → ℝ) (z₀ z : ℕ) : Finset ℕ :=
  (riBoxUpperSet D E z).filter (fun d ↦ ∀ p ∈ d.primeFactors, z₀ ≤ p)

/-- `z₀`-rough box-majorized Rosser–Iwaniec lower-sieve support set. -/
noncomputable def riBoxRoughLowerSet (D : ℝ) (E : ℕ → ℝ) (z₀ z : ℕ) : Finset ℕ :=
  (riBoxLowerSet D E z).filter (fun d ↦ ∀ p ∈ d.primeFactors, z₀ ≤ p)

/-- `z₀`-rough box-majorized upper main term `G⁺_{E, rough}(D, z₀, z)`. -/
noncomputable def riBoxRoughMainUpper (D : ℝ) (E : ℕ → ℝ) (z₀ z : ℕ) : ℝ :=
  ∑ d ∈ riBoxRoughUpperSet D E z₀ z, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)

/-- `z₀`-rough box-majorized lower main term `G⁻_{E, rough}(D, z₀, z)`. -/
noncomputable def riBoxRoughMainLower (D : ℝ) (E : ℕ → ℝ) (z₀ z : ℕ) : ℝ :=
  ∑ d ∈ riBoxRoughLowerSet D E z₀ z, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)

/-! ### Internal Helpers for `A2_04c2` -/

private lemma riDescPrimes_one_c2 : riDescPrimes 1 = [] := by
  simp [riDescPrimes]

private lemma mem_riDescPrimes_c2 {d p : ℕ} : p ∈ riDescPrimes d ↔ p ∈ d.primeFactors := by
  simp [riDescPrimes]

private lemma riDescPrimes_pairwise_c2 (d : ℕ) : (riDescPrimes d).Pairwise (· ≥ ·) :=
  Finset.pairwise_sort _ _

private lemma riDescPrimes_prod_eq_c2 {d : ℕ} (hd : Squarefree d) : (riDescPrimes d).prod = d := by
  rw [← Multiset.prod_coe, riDescPrimes, Finset.sort_eq]
  have h := Nat.prod_primeFactors_of_squarefree hd
  rwa [Finset.prod_eq_multiset_prod, Multiset.map_id'] at h

private lemma riDescPrimes_cons_c2 {p d' : ℕ} (hp : p.Prime) (hd' : Squarefree d')
    (hmax : ∀ q ∈ d'.primeFactors, q < p) :
    riDescPrimes (p * d') = p :: riDescPrimes d' := by
  have hp_not : p ∉ d'.primeFactors := fun h ↦ lt_irrefl p (hmax p h)
  have hpf : (p * d').primeFactors = Finset.cons p d'.primeFactors hp_not := by
    rw [Nat.primeFactors_mul hp.ne_zero hd'.ne_zero, hp.primeFactors,
      Finset.singleton_union, Finset.cons_eq_insert]
  rw [riDescPrimes, hpf]
  exact Finset.sort_cons (· ≥ ·) (fun q hq ↦ (hmax q hq).le) hp_not

private lemma list_prod_take_succ_nat_c2 {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    (L.take (i + 1)).prod = (L.take i).prod * L[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.prod_append, List.prod_singleton]

private lemma list_prod_le_map_c2 {L : List ℕ} {E : ℕ → ℝ}
    (hE : ∀ x ∈ L, (x : ℝ) ≤ E x) : ((L.prod : ℕ) : ℝ) ≤ (L.map E).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons, Nat.cast_mul, List.map_cons, List.prod_cons]
    have ha : (a : ℝ) ≤ E a := hE a List.mem_cons_self
    have ht : ((t.prod : ℕ) : ℝ) ≤ (t.map E).prod :=
      ih fun x hx ↦ hE x (List.mem_cons_of_mem a hx)
    exact mul_le_mul ha ht (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) ha)

private lemma list_map_prod_nonneg_c2 {L : List ℕ} {E : ℕ → ℝ}
    (hE : ∀ x ∈ L, 0 ≤ E x) : 0 ≤ (L.map E).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_nonneg (hE a List.mem_cons_self) (ih fun x hx ↦ hE x (List.mem_cons_of_mem a hx))

private lemma riBoxUpperList_nil_c2 (D : ℝ) (E : ℕ → ℝ) : riBoxUpperList D E [] :=
  fun _ hi _ ↦ absurd hi (by simp)

private lemma riBoxLowerList_nil_c2 (D : ℝ) (E : ℕ → ℝ) : riBoxLowerList D E [] :=
  fun _ hi _ ↦ absurd hi (by simp)

private lemma riBoxUpperList_cons_c2 {D : ℝ} {E : ℕ → ℝ} {p : ℕ} (hp : 0 < E p) {L' : List ℕ} :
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

private lemma riBoxLowerList_cons_c2 {D : ℝ} {E : ℕ → ℝ} {p : ℕ} (hp : 0 < E p) {L' : List ℕ} :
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

private lemma riBoxUpperList_prod_lt_c2 {D : ℝ} {E : ℕ → ℝ} {L : List ℕ}
    (hpair : L.Pairwise (· ≥ ·)) (hge : ∀ x ∈ L, 2 ≤ x)
    (hE : ∀ x ∈ L, (x : ℝ) ≤ E x)
    (hL : riBoxUpperList D E L) (hne : L ≠ []) : (L.prod : ℝ) < D := by
  have hm_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hE_take : ∀ i, ((L.take i).prod : ℝ) ≤ ((L.take i).map E).prod := fun i ↦
    list_prod_le_map_c2 fun x hx ↦ hE x (List.mem_of_mem_take hx)
  have htake_nn : ∀ i, 0 ≤ ((L.take i).map E).prod := fun i ↦
    list_map_prod_nonneg_c2 fun x hx ↦ le_trans (Nat.cast_nonneg x) (hE x (List.mem_of_mem_take hx))
  by_cases hodd : L.length % 2 = 1
  · set i := L.length - 1
    have hi : i < L.length := by omega
    have hprod : L.prod = (L.take i).prod * L[i] := by
      have h1 : i + 1 = L.length := by omega
      calc L.prod = (L.take L.length).prod := by rw [List.take_of_length_le (le_refl L.length)]
        _ = (L.take (i + 1)).prod := by rw [h1]
        _ = (L.take i).prod * L[i] := list_prod_take_succ_nat_c2 hi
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
        _ = (L.take (i + 1)).prod * L[i + 1] := list_prod_take_succ_nat_c2 hi1
        _ = (L.take i).prod * L[i] * L[i + 1] := by rw [list_prod_take_succ_nat_c2 hi]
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

private lemma riBoxLowerList_prod_le_c2 {D : ℝ} {E : ℕ → ℝ} {L : List ℕ}
    (hpair : L.Pairwise (· ≥ ·)) (hge : ∀ x ∈ L, 2 ≤ x)
    (hE : ∀ x ∈ L, (x : ℝ) ≤ E x) (hfirst : ∀ x ∈ L, (x : ℝ) ≤ D)
    (hL : riBoxLowerList D E L) (hne : L ≠ []) : (L.prod : ℝ) ≤ D := by
  have hm_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hE_take : ∀ i, ((L.take i).prod : ℝ) ≤ ((L.take i).map E).prod := fun i ↦
    list_prod_le_map_c2 fun x hx ↦ hE x (List.mem_of_mem_take hx)
  have htake_nn : ∀ i, 0 ≤ ((L.take i).map E).prod := fun i ↦
    list_map_prod_nonneg_c2 fun x hx ↦ le_trans (Nat.cast_nonneg x) (hE x (List.mem_of_mem_take hx))
  by_cases hm1 : L.length = 1
  · have hprod : L.prod = L[0] := by
      calc L.prod = (L.take L.length).prod := by rw [List.take_of_length_le (le_refl L.length)]
        _ = (L.take 1).prod := by rw [hm1]
        _ = (L.take 0).prod * L[0] := list_prod_take_succ_nat_c2 (by omega)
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
          _ = (L.take i).prod * L[i] := list_prod_take_succ_nat_c2 hi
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
          _ = (L.take (i + 1)).prod * L[i + 1] := list_prod_take_succ_nat_c2 hi1
          _ = (L.take i).prod * L[i] * L[i + 1] := by rw [list_prod_take_succ_nat_c2 hi]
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

private lemma riBoxRoughUpperSet_mem_iff {D : ℝ} (hD : 1 ≤ D) {E : ℕ → ℝ}
    (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p) {z₀ z d : ℕ} :
    d ∈ riBoxRoughUpperSet D E z₀ z ↔
      Squarefree d ∧ (∀ p ∈ d.primeFactors, z₀ ≤ p ∧ p < z) ∧
        riBoxUpperList D E (riDescPrimes d) := by
  simp only [riBoxRoughUpperSet, riBoxUpperSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hsq, hlt, hup⟩, hge⟩
    exact ⟨hsq, fun p hp ↦ ⟨hge p hp, hlt p hp⟩, hup⟩
  · rintro ⟨hsq, hb, hup⟩
    refine ⟨⟨⟨Nat.pos_of_ne_zero hsq.ne_zero, ?_⟩, hsq, fun p hp ↦ (hb p hp).2, hup⟩,
      fun p hp ↦ (hb p hp).1⟩
    apply Nat.le_floor
    by_cases hd1 : d = 1
    · simpa [hd1] using hD
    · have hne : riDescPrimes d ≠ [] := by
        intro hem
        have h1 : d = 1 := by simpa [hem] using (riDescPrimes_prod_eq_c2 hsq).symm
        exact hd1 h1
      have hge : ∀ x ∈ riDescPrimes d, 2 ≤ x := fun x hx ↦
        (Nat.prime_of_mem_primeFactors (mem_riDescPrimes_c2.mp hx)).two_le
      have hE' : ∀ x ∈ riDescPrimes d, (x : ℝ) ≤ E x :=
        fun x hx ↦ hE_ge x (by have := hge x hx; omega)
      have hlt := riBoxUpperList_prod_lt_c2 (riDescPrimes_pairwise_c2 d) hge hE' hup hne
      rw [riDescPrimes_prod_eq_c2 hsq] at hlt
      exact hlt.le

private lemma riBoxRoughLowerSet_mem_iff {D : ℝ} (hD : 1 ≤ D) {E : ℕ → ℝ}
    (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ z d : ℕ} (hzD : ∀ p ∈ z.primesBelow \ z₀.primesBelow, (p : ℝ) ≤ D) :
    d ∈ riBoxRoughLowerSet D E z₀ z ↔
      Squarefree d ∧ (∀ p ∈ d.primeFactors, z₀ ≤ p ∧ p < z) ∧
        riBoxLowerList D E (riDescPrimes d) := by
  simp only [riBoxRoughLowerSet, riBoxLowerSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hsq, hlt, hlo⟩, hge⟩
    exact ⟨hsq, fun p hp ↦ ⟨hge p hp, hlt p hp⟩, hlo⟩
  · rintro ⟨hsq, hb, hlo⟩
    refine ⟨⟨⟨Nat.pos_of_ne_zero hsq.ne_zero, ?_⟩, hsq, fun p hp ↦ (hb p hp).2, hlo⟩,
      fun p hp ↦ (hb p hp).1⟩
    apply Nat.le_floor
    by_cases hd1 : d = 1
    · simpa [hd1] using hD
    · have hne : riDescPrimes d ≠ [] := by
        intro hem
        have h1 : d = 1 := by simpa [hem] using (riDescPrimes_prod_eq_c2 hsq).symm
        exact hd1 h1
      have hge : ∀ x ∈ riDescPrimes d, 2 ≤ x := fun x hx ↦
        (Nat.prime_of_mem_primeFactors (mem_riDescPrimes_c2.mp hx)).two_le
      have hE' : ∀ x ∈ riDescPrimes d, (x : ℝ) ≤ E x :=
        fun x hx ↦ hE_ge x (by have := hge x hx; omega)
      have hfirst : ∀ x ∈ riDescPrimes d, (x : ℝ) ≤ D := fun x hx ↦ by
        have hxpf := mem_riDescPrimes_c2.mp hx
        have hxb := hb x hxpf
        have hx_mem : x ∈ z.primesBelow \ z₀.primesBelow := by
          rw [Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow]
          exact ⟨⟨hxb.2, Nat.prime_of_mem_primeFactors hxpf⟩,
            fun h ↦ absurd h.1 (not_lt.mpr hxb.1)⟩
        exact hzD x hx_mem
      have hle := riBoxLowerList_prod_le_c2 (riDescPrimes_pairwise_c2 d) hge hE' hfirst hlo hne
      rwa [riDescPrimes_prod_eq_c2 hsq] at hle

private lemma divisors_split_maxPrime_c2 {g p g' : ℕ} (hg : Squarefree g)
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

private lemma moebius_mul_prime_of_not_dvd_c2 {p d' : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ d') :
    ArithmeticFunction.moebius (p * d') = - ArithmeticFunction.moebius d' := by
  have hcop : Nat.Coprime p d' := hp.coprime_iff_not_dvd.mpr hndvd
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    ArithmeticFunction.moebius_apply_prime hp]
  ring

open Classical in
private lemma riBoxRough_buchstab_sign_inequalities_aux {E : ℕ → ℝ}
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
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, riDescPrimes_one_c2]; exact riBoxLowerList_nil_c2 D E⟩⟩
    have hup : (Finset.filter (fun d ↦ riBoxUpperList D E (riDescPrimes d)) (Nat.divisors 1)) = {1} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_one, ne_eq, one_ne_zero,
        not_false_eq_true, and_true, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, riDescPrimes_one_c2]; exact riBoxUpperList_nil_c2 D E⟩⟩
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
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, riDescPrimes_one_c2]; exact riBoxLowerList_nil_c2 D E⟩⟩
      have hup : (Finset.filter (fun d ↦ riBoxUpperList D E (riDescPrimes d)) (Nat.divisors 1)) = {1} := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_one, ne_eq, one_ne_zero,
          not_false_eq_true, and_true, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, riDescPrimes_one_c2]; exact riBoxUpperList_nil_c2 D E⟩⟩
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
      obtain ⟨hdiv_eq, hdiv_disj⟩ := divisors_split_maxPrime_c2 hg hp hg_eq hp_not_dvd
      have h_sub_prop : ∀ d' ∈ g'.divisors,
          Squarefree d' ∧ ¬ p ∣ d' ∧ riDescPrimes (p * d') = p :: riDescPrimes d' := by
        intro d' hd'
        have hd'_dvd : d' ∣ g' := (Nat.mem_divisors.mp hd').1
        have hd'_sq : Squarefree d' := hg'.squarefree_of_dvd hd'_dvd
        have hd'_ndvd : ¬ p ∣ d' := fun h ↦ hp_not_dvd (h.trans hd'_dvd)
        have hd'_max : ∀ q ∈ d'.primeFactors, q < p := fun q hq ↦
          hmax q (Nat.primeFactors_mono hd'_dvd hg'.ne_zero hq)
        exact ⟨hd'_sq, hd'_ndvd, riDescPrimes_cons_c2 hp hd'_sq hd'_max⟩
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
            rw [hdesc, riBoxLowerList_cons_c2 hEp_pos] at hlo
            exact hlo
          · rintro ⟨d', ⟨hd', hup'⟩, rfl⟩
            refine ⟨⟨d', hd', rfl⟩, ?_⟩
            obtain ⟨_, _, hdesc⟩ := h_sub_prop d' hd'
            rw [hdesc, riBoxLowerList_cons_c2 hEp_pos]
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
          simp [moebius_mul_prime_of_not_dvd_c2 hp hd'_ndvd]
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
              rw [hdesc, riBoxUpperList_cons_c2 hEp_pos] at hup
              exact hup.2
            · rintro ⟨d', ⟨hd', hlo'⟩, rfl⟩
              refine ⟨⟨d', hd', rfl⟩, ?_⟩
              obtain ⟨_, _, hdesc⟩ := h_sub_prop d' hd'
              rw [hdesc, riBoxUpperList_cons_c2 hEp_pos]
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
            simp [moebius_mul_prime_of_not_dvd_c2 hp hd'_ndvd]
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
            rw [hdesc, riBoxUpperList_cons_c2 hEp_pos] at hup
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

private lemma riBoxRough_buchstab_sign_inequalities {D : ℝ} (hD : 1 ≤ D) {E : ℕ → ℝ}
    (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p) {z₀ z g : ℕ}
    (hzD : ∀ p ∈ z.primesBelow \ z₀.primesBelow, (p : ℝ) ≤ D)
    (hg : Squarefree g) (hg_rough : ∀ p ∈ g.primeFactors, z₀ ≤ p ∧ p < z) :
    (∑ d ∈ (riBoxRoughLowerSet D E z₀ z).filter (· ∣ g), (ArithmeticFunction.moebius d : ℝ)) ≤
        (if g = 1 then (1 : ℝ) else 0) ∧
    (if g = 1 then (1 : ℝ) else 0) ≤
        (∑ d ∈ (riBoxRoughUpperSet D E z₀ z).filter (· ∣ g), (ArithmeticFunction.moebius d : ℝ)) := by
  classical
  have hlow_eq :
      (riBoxRoughLowerSet D E z₀ z).filter (· ∣ g) =
        g.divisors.filter (fun d ↦ riBoxLowerList D E (riDescPrimes d)) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, riBoxRoughLowerSet_mem_iff hD hE_ge hzD]
    constructor
    · rintro ⟨⟨_, _, hlo⟩, hdvd⟩
      exact ⟨⟨hdvd, hg.ne_zero⟩, hlo⟩
    · rintro ⟨⟨hdvd, _⟩, hlo⟩
      refine ⟨⟨hg.squarefree_of_dvd hdvd, ?_, hlo⟩, hdvd⟩
      intro p hp
      exact hg_rough p (Nat.primeFactors_mono hdvd hg.ne_zero hp)
  have hup_eq :
      (riBoxRoughUpperSet D E z₀ z).filter (· ∣ g) =
        g.divisors.filter (fun d ↦ riBoxUpperList D E (riDescPrimes d)) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, riBoxRoughUpperSet_mem_iff hD hE_ge]
    constructor
    · rintro ⟨⟨_, _, hup⟩, hdvd⟩
      exact ⟨⟨hdvd, hg.ne_zero⟩, hup⟩
    · rintro ⟨⟨hdvd, _⟩, hup⟩
      refine ⟨⟨hg.squarefree_of_dvd hdvd, ?_, hup⟩, hdvd⟩
      intro p hp
      exact hg_rough p (Nat.primeFactors_mono hdvd hg.ne_zero hp)
  rw [hlow_eq, hup_eq]
  exact riBoxRough_buchstab_sign_inequalities_aux hE_ge g.primeFactors.card
    (lt_of_lt_of_le zero_lt_one hD) hg le_rfl

/-- **A2_04c2.1 (`z₀`-Rough Box-Majorized Sieve Bounds, Exact Buchstab Recursion & Sandwich)**:
For `1 ≤ D`, prime majorant `E` (`∀ p ≥ 1, p ≤ E p`), and `2 ≤ z₀ ≤ z` (`∀ p ∈ [z₀, z), E p ≤ D`):
1. Combinatorial lower/upper bounds for `#{m ∈ A | ∀ p ∈ z.primesBelow \ z₀.primesBelow, ¬ p ∣ m}`.
2. Exact Buchstab recursion with base value `1` at `z = z₀`.
3. Exact sandwich against `∏ p ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / p)`. -/
theorem riBoxRough_siftedCount_bounds_and_recursion {D : ℝ} (hD : 1 ≤ D) {E : ℕ → ℝ}
    (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    {z₀ z : ℕ} (hz₀ : 2 ≤ z₀) (hz : z₀ ≤ z)
    (hzE : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ D) :
    (∀ (A : Finset ℕ), (∀ m ∈ A, 0 < m) →
      (∑ d ∈ riBoxRoughLowerSet D E z₀ z,
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)) ≤
        ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow \ z₀.primesBelow, ¬ p ∣ m)).card : ℝ) ∧
      ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow \ z₀.primesBelow, ¬ p ∣ m)).card : ℝ) ≤
        (∑ d ∈ riBoxRoughUpperSet D E z₀ z,
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ))) ∧
    (riBoxRoughMainUpper D E z₀ z = 1 -
      ∑ p ∈ (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ (E p) ^ 3 < D),
        (1 / (p : ℝ)) * riBoxRoughMainLower (D / E p) E z₀ p) ∧
    (riBoxRoughMainLower D E z₀ z = 1 -
      ∑ p ∈ z.primesBelow \ z₀.primesBelow,
        (1 / (p : ℝ)) * riBoxRoughMainUpper (D / E p) E z₀ p) ∧
    (riBoxRoughMainLower D E z₀ z ≤
        ∏ p ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / (p : ℝ)) ≤
        riBoxRoughMainUpper D E z₀ z) := by
  have _ := hz₀
  have _ := hz
  have hzD : ∀ p ∈ z.primesBelow \ z₀.primesBelow, (p : ℝ) ≤ D := fun p hp ↦
    le_trans (hE_ge p (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2.one_le) (hzE p hp)
  set P_rough := ∏ p ∈ z.primesBelow \ z₀.primesBelow, p
  have hP_prime : ∀ p ∈ z.primesBelow \ z₀.primesBelow, p.Prime := fun p hp ↦
    (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2
  have hP_pf : P_rough.primeFactors = z.primesBelow \ z₀.primesBelow :=
    Nat.primeFactors_prod hP_prime
  have hP_sq : Squarefree P_rough := by
    have h := Nat.squarefree_prod_primeFactors P_rough
    rwa [hP_pf] at h
  have hpart1 : ∀ (A : Finset ℕ), (∀ m ∈ A, 0 < m) →
      (∑ d ∈ riBoxRoughLowerSet D E z₀ z,
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)) ≤
        ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow \ z₀.primesBelow, ¬ p ∣ m)).card : ℝ) ∧
      ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow \ z₀.primesBelow, ¬ p ∣ m)).card : ℝ) ≤
        (∑ d ∈ riBoxRoughUpperSet D E z₀ z,
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)) := by
    intro A hA
    have hd_dvd_P_of_low : ∀ d ∈ riBoxRoughLowerSet D E z₀ z, d ∣ P_rough := by
      intro d hd
      rw [riBoxRoughLowerSet_mem_iff hD hE_ge hzD] at hd
      rw [← Nat.prod_primeFactors_of_squarefree hd.1]
      exact Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦ by
        rw [Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow]
        exact ⟨⟨(hd.2.1 p hp).2, Nat.prime_of_mem_primeFactors hp⟩,
          fun h ↦ absurd h.1 (not_lt.mpr (hd.2.1 p hp).1)⟩
    have hd_dvd_P_of_up : ∀ d ∈ riBoxRoughUpperSet D E z₀ z, d ∣ P_rough := by
      intro d hd
      rw [riBoxRoughUpperSet_mem_iff hD hE_ge] at hd
      rw [← Nat.prod_primeFactors_of_squarefree hd.1]
      exact Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦ by
        rw [Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow]
        exact ⟨⟨(hd.2.1 p hp).2, Nat.prime_of_mem_primeFactors hp⟩,
          fun h ↦ absurd h.1 (not_lt.mpr (hd.2.1 p hp).1)⟩
    have hg_iff : ∀ m ∈ A,
        (∀ p ∈ z.primesBelow \ z₀.primesBelow, ¬ p ∣ m) ↔ Nat.gcd m P_rough = 1 := by
      intro m hm
      constructor
      · intro h
        by_contra hne
        have _ : 0 < Nat.gcd m P_rough := Nat.gcd_pos_of_pos_left P_rough (hA m hm)
        set q := (Nat.gcd m P_rough).minFac
        have hq : q.Prime := Nat.minFac_prime hne
        have hqd : q ∣ Nat.gcd m P_rough := Nat.minFac_dvd _
        have hqm : q ∣ m := hqd.trans (Nat.gcd_dvd_left m P_rough)
        have hqP : q ∣ P_rough := hqd.trans (Nat.gcd_dvd_right m P_rough)
        have hq_mem : q ∈ z.primesBelow \ z₀.primesBelow := by
          rw [← hP_pf]
          exact Nat.mem_primeFactors.mpr ⟨hq, hqP, hP_sq.ne_zero⟩
        exact h q hq_mem hqm
      · intro hgcd p hp hpm
        have hpP : p ∣ P_rough := Finset.dvd_prod_of_mem _ hp
        have hpd : p ∣ Nat.gcd m P_rough := Nat.dvd_gcd hpm hpP
        rw [hgcd] at hpd
        exact (hP_prime p hp).not_dvd_one hpd
    have hsift_eq :
        ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow \ z₀.primesBelow, ¬ p ∣ m)).card : ℝ) =
          ∑ m ∈ A, (if Nat.gcd m P_rough = 1 then (1 : ℝ) else 0) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      by_cases h : ∀ p ∈ z.primesBelow \ z₀.primesBelow, ¬ p ∣ m
      · rw [ite_eq_left h, ite_eq_left ((hg_iff m hm).mp h)]; norm_num
      · have h' : Nat.gcd m P_rough ≠ 1 := fun heq ↦ h ((hg_iff m hm).mpr heq)
        rw [ite_eq_right h, ite_eq_right h']; norm_num
    have hpoint : ∀ m ∈ A,
        (∑ d ∈ (riBoxRoughLowerSet D E z₀ z).filter (· ∣ Nat.gcd m P_rough),
            (ArithmeticFunction.moebius d : ℝ)) ≤
          (if Nat.gcd m P_rough = 1 then (1 : ℝ) else 0) ∧
        (if Nat.gcd m P_rough = 1 then (1 : ℝ) else 0) ≤
          (∑ d ∈ (riBoxRoughUpperSet D E z₀ z).filter (· ∣ Nat.gcd m P_rough),
            (ArithmeticFunction.moebius d : ℝ)) := by
      intro m _
      refine riBoxRough_buchstab_sign_inequalities hD hE_ge hzD (Squarefree.gcd_right m hP_sq)
        fun p hp ↦ ?_
      have hpP : p ∈ P_rough.primeFactors :=
        Nat.primeFactors_mono (Nat.gcd_dvd_right m P_rough) hP_sq.ne_zero hp
      rw [hP_pf, Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow] at hpP
      refine ⟨?_, hpP.1.1⟩
      by_contra hlt
      exact hpP.2 ⟨lt_of_not_ge hlt, hpP.1.2⟩
    have hlow_sum :
        (∑ d ∈ riBoxRoughLowerSet D E z₀ z,
            (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)) =
          ∑ m ∈ A, ∑ d ∈ (riBoxRoughLowerSet D E z₀ z).filter (· ∣ Nat.gcd m P_rough),
            (ArithmeticFunction.moebius d : ℝ) := by
      calc ∑ d ∈ riBoxRoughLowerSet D E z₀ z,
            (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)
        _ = ∑ d ∈ riBoxRoughLowerSet D E z₀ z, ∑ m ∈ A,
            (if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
        _ = ∑ m ∈ A, ∑ d ∈ riBoxRoughLowerSet D E z₀ z,
            (if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) := Finset.sum_comm
        _ = ∑ m ∈ A, ∑ d ∈ (riBoxRoughLowerSet D E z₀ z).filter (· ∣ Nat.gcd m P_rough),
            (ArithmeticFunction.moebius d : ℝ) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext d
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro hd
          exact ⟨fun hdm ↦ Nat.dvd_gcd hdm (hd_dvd_P_of_low d hd),
            fun hdg ↦ hdg.trans (Nat.gcd_dvd_left m P_rough)⟩
    have hup_sum :
        (∑ d ∈ riBoxRoughUpperSet D E z₀ z,
            (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)) =
          ∑ m ∈ A, ∑ d ∈ (riBoxRoughUpperSet D E z₀ z).filter (· ∣ Nat.gcd m P_rough),
            (ArithmeticFunction.moebius d : ℝ) := by
      calc ∑ d ∈ riBoxRoughUpperSet D E z₀ z,
            (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ)
        _ = ∑ d ∈ riBoxRoughUpperSet D E z₀ z, ∑ m ∈ A,
            (if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
        _ = ∑ m ∈ A, ∑ d ∈ riBoxRoughUpperSet D E z₀ z,
            (if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) := Finset.sum_comm
        _ = ∑ m ∈ A, ∑ d ∈ (riBoxRoughUpperSet D E z₀ z).filter (· ∣ Nat.gcd m P_rough),
            (ArithmeticFunction.moebius d : ℝ) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext d
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro hd
          exact ⟨fun hdm ↦ Nat.dvd_gcd hdm (hd_dvd_P_of_up d hd),
            fun hdg ↦ hdg.trans (Nat.gcd_dvd_left m P_rough)⟩
    rw [hsift_eq, hlow_sum, hup_sum]
    exact ⟨Finset.sum_le_sum fun m hm ↦ (hpoint m hm).1, Finset.sum_le_sum fun m hm ↦ (hpoint m hm).2⟩
  have h1_up : 1 ∈ riBoxRoughUpperSet D E z₀ z := by
    rw [riBoxRoughUpperSet_mem_iff hD hE_ge]
    exact ⟨squarefree_one, by simp, by rw [riDescPrimes_one_c2]; exact riBoxUpperList_nil_c2 D E⟩
  have h1_low : 1 ∈ riBoxRoughLowerSet D E z₀ z := by
    rw [riBoxRoughLowerSet_mem_iff hD hE_ge hzD]
    exact ⟨squarefree_one, by simp, by rw [riDescPrimes_one_c2]; exact riBoxLowerList_nil_c2 D E⟩
  have hpart2 :
      riBoxRoughMainUpper D E z₀ z = 1 -
        ∑ p ∈ (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ (E p) ^ 3 < D),
          (1 / (p : ℝ)) * riBoxRoughMainLower (D / E p) E z₀ p := by
    set S := (z.primesBelow \ z₀.primesBelow).filter (fun p : ℕ ↦ (E p) ^ 3 < D)
    set T : ℕ → Finset ℕ := fun p ↦ riBoxRoughLowerSet (D / E p) E z₀ p
    have hp_facts : ∀ p ∈ S, p.Prime ∧ z₀ ≤ p ∧ p < z ∧ (E p) ^ 3 < D ∧
        0 < E p ∧ (1 : ℝ) ≤ D / E p ∧ ∀ q ∈ p.primesBelow \ z₀.primesBelow, (q : ℝ) ≤ D / E p := by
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
      have hq_Dp : ∀ q ∈ p.primesBelow \ z₀.primesBelow, (q : ℝ) ≤ D / E p := fun q hq ↦ by
        have hqp : (q : ℝ) ≤ (p : ℝ) :=
          Nat.cast_le.mpr (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hq).1).1.le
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
      rw [riBoxRoughLowerSet_mem_iff h1_Dp₁ hE_ge hp₁_le] at hd₁_mem
      rw [riBoxRoughLowerSet_mem_iff h1_Dp₂ hE_ge hp₂_le] at hd₂_mem
      have hp₂_dvd : p₂ ∣ p₁ * d₁ := ⟨d₂, heq.symm⟩
      have hp₂_ndvd_p₁ : ¬ p₂ ∣ p₁ := fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp₂_prime hp₁_prime).mp h).symm
      have hp₂_dvd_d₁ : p₂ ∣ d₁ := (hp₂_prime.coprime_iff_not_dvd.mpr hp₂_ndvd_p₁).dvd_of_dvd_mul_left hp₂_dvd
      have hp₂_lt_p₁ : p₂ < p₁ :=
        (hd₁_mem.2.1 p₂ (Nat.mem_primeFactors.mpr ⟨hp₂_prime, hp₂_dvd_d₁, hd₁_mem.1.ne_zero⟩)).2
      have hp₁_dvd : p₁ ∣ p₂ * d₂ := ⟨d₁, heq⟩
      have hp₁_ndvd_p₂ : ¬ p₁ ∣ p₂ := fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp₁_prime hp₂_prime).mp h)
      have hp₁_dvd_d₂ : p₁ ∣ d₂ := (hp₁_prime.coprime_iff_not_dvd.mpr hp₁_ndvd_p₂).dvd_of_dvd_mul_left hp₁_dvd
      have hp₁_lt_p₂ : p₁ < p₂ :=
        (hd₂_mem.2.1 p₁ (Nat.mem_primeFactors.mpr ⟨hp₁_prime, hp₁_dvd_d₂, hd₂_mem.1.ne_zero⟩)).2
      omega
    have hbi : S.biUnion (fun p ↦ (T p).image (p * ·)) = riBoxRoughUpperSet D E z₀ z \ {1} := by
      ext d
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton,
        riBoxRoughUpperSet_mem_iff hD hE_ge]
      constructor
      · rintro ⟨p, hp, d', hd', rfl⟩
        obtain ⟨hp_prime, hp_ge_z₀, hp_lt_z, hp3, hEp_pos, h1_Dp, hp_le_Dp⟩ := hp_facts p hp
        rw [riBoxRoughLowerSet_mem_iff h1_Dp hE_ge hp_le_Dp] at hd'
        have hp_not_mem : p ∉ d'.primeFactors := fun h ↦ lt_irrefl p (hd'.2.1 p h).2
        have hcop : Nat.Coprime p d' := hp_prime.coprime_iff_not_dvd.mpr
          fun h ↦ hp_not_mem (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hd'.1.ne_zero⟩)
        have hsq : Squarefree (p * d') := (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, hd'.1⟩
        have hpf : (p * d').primeFactors = insert p d'.primeFactors := by
          rw [Nat.primeFactors_mul hp_prime.ne_zero hd'.1.ne_zero, hp_prime.primeFactors,
            Finset.singleton_union]
        refine ⟨⟨hsq, fun q hq ↦ ?_, ?_⟩, ?_⟩
        · rw [hpf, Finset.mem_insert] at hq
          rcases hq with rfl | hq'
          · exact ⟨hp_ge_z₀, hp_lt_z⟩
          · exact ⟨(hd'.2.1 q hq').1, lt_trans (hd'.2.1 q hq').2 hp_lt_z⟩
        · rw [riDescPrimes_cons_c2 hp_prime hd'.1 (fun q hq ↦ (hd'.2.1 q hq).2),
            riBoxUpperList_cons_c2 hEp_pos]
          exact ⟨hp3, hd'.2.2⟩
        · intro heq1
          have h1 : p ∣ 1 := heq1 ▸ dvd_mul_right p d'
          exact hp_prime.not_dvd_one h1
      · rintro ⟨⟨hsq, hb, hup⟩, hd1⟩
        have hne : d.primeFactors.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hem
          apply hd1
          rw [← Nat.prod_primeFactors_of_squarefree hsq, hem, Finset.prod_empty]
        set p := d.primeFactors.max' hne
        have hp_mem : p ∈ d.primeFactors := Finset.max'_mem d.primeFactors hne
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        obtain ⟨hp_ge_z₀, hp_lt_z⟩ := hb p hp_mem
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
          rw [hd_eq]; exact riDescPrimes_cons_c2 hp_prime hd'_sq hd'_max
        rw [hdesc, riBoxUpperList_cons_c2 hEp_pos] at hup
        have hp_in_S : p ∈ S := by
          rw [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow]
          exact ⟨⟨⟨hp_lt_z, hp_prime⟩, fun h ↦ absurd h.1 (not_lt.mpr hp_ge_z₀)⟩, hup.1⟩
        obtain ⟨_, _, _, _, _, h1_Dp, hp_le_Dp⟩ := hp_facts p hp_in_S
        refine ⟨p, hp_in_S, d', ?_, hd_eq.symm⟩
        rw [riBoxRoughLowerSet_mem_iff h1_Dp hE_ge hp_le_Dp]
        refine ⟨hd'_sq, fun q hq ↦ ?_, hup.2⟩
        have hq_d : q ∈ d.primeFactors := by
          rw [hd_eq, Nat.primeFactors_mul hp_prime.ne_zero hd'_sq.ne_zero]
          exact Finset.mem_union_right _ hq
        exact ⟨(hb q hq_d).1, hd'_max q hq⟩
    have hsum_diff :
        ∑ d ∈ riBoxRoughUpperSet D E z₀ z \ {1}, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) =
          - ∑ p ∈ S, (1 / (p : ℝ)) * riBoxRoughMainLower (D / E p) E z₀ p := by
      rw [← hbi, Finset.sum_biUnion hdisj, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨hp_prime, _, _, _, _, h1_Dp, hp_le_Dp⟩ := hp_facts p hp
      rw [Finset.sum_image]
      · rw [riBoxRoughMainLower, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d' hd' ↦ ?_
        rw [riBoxRoughLowerSet_mem_iff h1_Dp hE_ge hp_le_Dp] at hd'
        have hp_not_dvd : ¬ p ∣ d' := fun h ↦
          lt_irrefl p (hd'.2.1 p (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hd'.1.ne_zero⟩)).2
        rw [moebius_mul_prime_of_not_dvd_c2 hp_prime hp_not_dvd, Int.cast_neg, Nat.cast_mul]
        ring
      · intro a _ b _ hab
        exact mul_left_cancel₀ hp_prime.ne_zero hab
    have hsplit := Finset.sum_sdiff (Finset.singleton_subset_iff.mpr h1_up)
      (f := fun d ↦ (ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
    have h1_val : ∑ d ∈ ({1} : Finset ℕ), (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) = 1 := by simp
    change ∑ d ∈ riBoxRoughUpperSet D E z₀ z \ {1}, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) +
      ∑ d ∈ ({1} : Finset ℕ), (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) =
        riBoxRoughMainUpper D E z₀ z at hsplit
    rw [← hsplit, hsum_diff, h1_val]
    ring
  have hpart3 :
      riBoxRoughMainLower D E z₀ z = 1 -
        ∑ p ∈ z.primesBelow \ z₀.primesBelow,
          (1 / (p : ℝ)) * riBoxRoughMainUpper (D / E p) E z₀ p := by
    set S := z.primesBelow \ z₀.primesBelow
    set T : ℕ → Finset ℕ := fun p ↦ riBoxRoughUpperSet (D / E p) E z₀ p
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
      have hEp_le_D : E p ≤ D := hzE p (Finset.mem_sdiff.mpr
        ⟨Nat.mem_primesBelow.mpr ⟨hp_lt_z, hp_prime⟩,
          fun h ↦ absurd (Nat.mem_primesBelow.mp h).1 (not_lt.mpr hp_ge_z₀)⟩)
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
      rw [riBoxRoughUpperSet_mem_iff h1_Dp₁ hE_ge] at hd₁_mem
      rw [riBoxRoughUpperSet_mem_iff h1_Dp₂ hE_ge] at hd₂_mem
      have hp₂_dvd : p₂ ∣ p₁ * d₁ := ⟨d₂, heq.symm⟩
      have hp₂_ndvd_p₁ : ¬ p₂ ∣ p₁ := fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp₂_prime hp₁_prime).mp h).symm
      have hp₂_dvd_d₁ : p₂ ∣ d₁ := (hp₂_prime.coprime_iff_not_dvd.mpr hp₂_ndvd_p₁).dvd_of_dvd_mul_left hp₂_dvd
      have hp₂_lt_p₁ : p₂ < p₁ :=
        (hd₁_mem.2.1 p₂ (Nat.mem_primeFactors.mpr ⟨hp₂_prime, hp₂_dvd_d₁, hd₁_mem.1.ne_zero⟩)).2
      have hp₁_dvd : p₁ ∣ p₂ * d₂ := ⟨d₁, heq⟩
      have hp₁_ndvd_p₂ : ¬ p₁ ∣ p₂ := fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp₁_prime hp₂_prime).mp h)
      have hp₁_dvd_d₂ : p₁ ∣ d₂ := (hp₁_prime.coprime_iff_not_dvd.mpr hp₁_ndvd_p₂).dvd_of_dvd_mul_left hp₁_dvd
      have hp₁_lt_p₂ : p₁ < p₂ :=
        (hd₂_mem.2.1 p₁ (Nat.mem_primeFactors.mpr ⟨hp₁_prime, hp₁_dvd_d₂, hd₂_mem.1.ne_zero⟩)).2
      omega
    have hbi : S.biUnion (fun p ↦ (T p).image (p * ·)) = riBoxRoughLowerSet D E z₀ z \ {1} := by
      ext d
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton,
        riBoxRoughLowerSet_mem_iff hD hE_ge hzD]
      constructor
      · rintro ⟨p, hp, d', hd', rfl⟩
        obtain ⟨hp_prime, hp_ge_z₀, hp_lt_z, hEp_pos, h1_Dp⟩ := hp_facts p hp
        rw [riBoxRoughUpperSet_mem_iff h1_Dp hE_ge] at hd'
        have hp_not_mem : p ∉ d'.primeFactors := fun h ↦ lt_irrefl p (hd'.2.1 p h).2
        have hcop : Nat.Coprime p d' := hp_prime.coprime_iff_not_dvd.mpr
          fun h ↦ hp_not_mem (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hd'.1.ne_zero⟩)
        have hsq : Squarefree (p * d') := (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, hd'.1⟩
        have hpf : (p * d').primeFactors = insert p d'.primeFactors := by
          rw [Nat.primeFactors_mul hp_prime.ne_zero hd'.1.ne_zero, hp_prime.primeFactors,
            Finset.singleton_union]
        refine ⟨⟨hsq, fun q hq ↦ ?_, ?_⟩, ?_⟩
        · rw [hpf, Finset.mem_insert] at hq
          rcases hq with rfl | hq'
          · exact ⟨hp_ge_z₀, hp_lt_z⟩
          · exact ⟨(hd'.2.1 q hq').1, lt_trans (hd'.2.1 q hq').2 hp_lt_z⟩
        · rw [riDescPrimes_cons_c2 hp_prime hd'.1 (fun q hq ↦ (hd'.2.1 q hq).2),
            riBoxLowerList_cons_c2 hEp_pos]
          exact hd'.2.2
        · intro heq1
          have h1 : p ∣ 1 := heq1 ▸ dvd_mul_right p d'
          exact hp_prime.not_dvd_one h1
      · rintro ⟨⟨hsq, hb, hlo⟩, hd1⟩
        have hne : d.primeFactors.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hem
          apply hd1
          rw [← Nat.prod_primeFactors_of_squarefree hsq, hem, Finset.prod_empty]
        set p := d.primeFactors.max' hne
        have hp_mem : p ∈ d.primeFactors := Finset.max'_mem d.primeFactors hne
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        obtain ⟨hp_ge_z₀, hp_lt_z⟩ := hb p hp_mem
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
          rw [hd_eq]; exact riDescPrimes_cons_c2 hp_prime hd'_sq hd'_max
        rw [hdesc, riBoxLowerList_cons_c2 hEp_pos] at hlo
        have hp_in_S : p ∈ S := by
          rw [Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow]
          exact ⟨⟨hp_lt_z, hp_prime⟩, fun h ↦ absurd h.1 (not_lt.mpr hp_ge_z₀)⟩
        obtain ⟨_, _, _, _, h1_Dp⟩ := hp_facts p hp_in_S
        refine ⟨p, hp_in_S, d', ?_, hd_eq.symm⟩
        rw [riBoxRoughUpperSet_mem_iff h1_Dp hE_ge]
        refine ⟨hd'_sq, fun q hq ↦ ?_, hlo⟩
        have hq_d : q ∈ d.primeFactors := by
          rw [hd_eq, Nat.primeFactors_mul hp_prime.ne_zero hd'_sq.ne_zero]
          exact Finset.mem_union_right _ hq
        exact ⟨(hb q hq_d).1, hd'_max q hq⟩
    have hsum_diff :
        ∑ d ∈ riBoxRoughLowerSet D E z₀ z \ {1}, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) =
          - ∑ p ∈ S, (1 / (p : ℝ)) * riBoxRoughMainUpper (D / E p) E z₀ p := by
      rw [← hbi, Finset.sum_biUnion hdisj, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨hp_prime, _, _, _, h1_Dp⟩ := hp_facts p hp
      rw [Finset.sum_image]
      · rw [riBoxRoughMainUpper, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d' hd' ↦ ?_
        rw [riBoxRoughUpperSet_mem_iff h1_Dp hE_ge] at hd'
        have hp_not_dvd : ¬ p ∣ d' := fun h ↦
          lt_irrefl p (hd'.2.1 p (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hd'.1.ne_zero⟩)).2
        rw [moebius_mul_prime_of_not_dvd_c2 hp_prime hp_not_dvd, Int.cast_neg, Nat.cast_mul]
        ring
      · intro a _ b _ hab
        exact mul_left_cancel₀ hp_prime.ne_zero hab
    have hsplit := Finset.sum_sdiff (Finset.singleton_subset_iff.mpr h1_low)
      (f := fun d ↦ (ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
    have h1_val : ∑ d ∈ ({1} : Finset ℕ), (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) = 1 := by simp
    change ∑ d ∈ riBoxRoughLowerSet D E z₀ z \ {1}, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) +
      ∑ d ∈ ({1} : Finset ℕ), (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) =
        riBoxRoughMainLower D E z₀ z at hsplit
    rw [← hsplit, hsum_diff, h1_val]
    ring
  have hpart4 :
      riBoxRoughMainLower D E z₀ z ≤
          ∏ p ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / (p : ℝ)) ∧
        ∏ p ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / (p : ℝ)) ≤
          riBoxRoughMainUpper D E z₀ z := by
    have hP_pos : 0 < P_rough := Nat.pos_of_ne_zero hP_sq.ne_zero
    have hP_pos_real : (0 : ℝ) < (P_rough : ℝ) := Nat.cast_pos.mpr hP_pos
    obtain ⟨hA_lo, hA_up⟩ := hpart1 (Finset.Icc 1 P_rough) fun m hm ↦ (Finset.mem_Icc.mp hm).1
    have hdiv_card : ∀ d : ℕ, d ∣ P_rough → 1 ≤ d →
        ((Finset.Icc 1 P_rough).filter (d ∣ ·)).card = P_rough / d := by
      intro d hd hd1
      have himg : (Finset.Icc 1 (P_rough / d)).image (d * ·) =
          (Finset.Icc 1 P_rough).filter (d ∣ ·) := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
          refine ⟨⟨Nat.mul_pos hd1 hk1, ?_⟩, dvd_mul_right d k⟩
          calc d * k ≤ d * (P_rough / d) := Nat.mul_le_mul_left d hk2
            _ = P_rough := Nat.mul_div_cancel' hd
        · rintro ⟨⟨hm1, hmP⟩, k, rfl⟩
          refine ⟨k, ⟨?_, ?_⟩, rfl⟩
          · by_contra h0
            have : k = 0 := by omega
            subst this; simp at hm1
          · exact Nat.le_div_iff_mul_le hd1 |>.mpr (by rwa [mul_comm])
      rw [← himg, Finset.card_image_of_injective _ (fun a b hab ↦ mul_left_cancel₀ (by omega) hab)]
      simp
    have hlow_eq :
        (∑ d ∈ riBoxRoughLowerSet D E z₀ z,
            (ArithmeticFunction.moebius d : ℝ) * (((Finset.Icc 1 P_rough).filter (d ∣ ·)).card : ℝ)) =
          (P_rough : ℝ) * riBoxRoughMainLower D E z₀ z := by
      rw [riBoxRoughMainLower, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [riBoxRoughLowerSet_mem_iff hD hE_ge hzD] at hd
      have hd_dvd : d ∣ P_rough := by
        rw [← Nat.prod_primeFactors_of_squarefree hd.1]
        exact Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦ by
          rw [Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow]
          exact ⟨⟨(hd.2.1 p hp).2, Nat.prime_of_mem_primeFactors hp⟩,
            fun h ↦ absurd h.1 (not_lt.mpr (hd.2.1 p hp).1)⟩
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd.1.ne_zero
      rw [hdiv_card d hd_dvd hd1]
      have hdiv_cast : ((P_rough / d : ℕ) : ℝ) = (P_rough : ℝ) / (d : ℝ) := by
        obtain ⟨k, hk⟩ := hd_dvd
        have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        rw [hk, Nat.mul_div_cancel_left _ (by omega)]
        push_cast
        field_simp [hd_ne]
      rw [hdiv_cast]
      ring
    have hup_eq :
        (∑ d ∈ riBoxRoughUpperSet D E z₀ z,
            (ArithmeticFunction.moebius d : ℝ) * (((Finset.Icc 1 P_rough).filter (d ∣ ·)).card : ℝ)) =
          (P_rough : ℝ) * riBoxRoughMainUpper D E z₀ z := by
      rw [riBoxRoughMainUpper, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [riBoxRoughUpperSet_mem_iff hD hE_ge] at hd
      have hd_dvd : d ∣ P_rough := by
        rw [← Nat.prod_primeFactors_of_squarefree hd.1]
        exact Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦ by
          rw [Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow]
          exact ⟨⟨(hd.2.1 p hp).2, Nat.prime_of_mem_primeFactors hp⟩,
            fun h ↦ absurd h.1 (not_lt.mpr (hd.2.1 p hp).1)⟩
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd.1.ne_zero
      rw [hdiv_card d hd_dvd hd1]
      have hdiv_cast : ((P_rough / d : ℕ) : ℝ) = (P_rough : ℝ) / (d : ℝ) := by
        obtain ⟨k, hk⟩ := hd_dvd
        have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        rw [hk, Nat.mul_div_cancel_left _ (by omega)]
        push_cast
        field_simp [hd_ne]
      rw [hdiv_cast]
      ring
    have hcop_iff : ∀ m ∈ Finset.Icc 1 P_rough,
        (∀ p ∈ z.primesBelow \ z₀.primesBelow, ¬ p ∣ m) ↔ Nat.Coprime m P_rough := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      constructor
      · intro h
        by_contra hnc
        set q := (Nat.gcd m P_rough).minFac
        have hq : q.Prime := Nat.minFac_prime hnc
        have hqd : q ∣ Nat.gcd m P_rough := Nat.minFac_dvd _
        have hqm : q ∣ m := hqd.trans (Nat.gcd_dvd_left m P_rough)
        have hqP : q ∣ P_rough := hqd.trans (Nat.gcd_dvd_right m P_rough)
        have hq_mem : q ∈ z.primesBelow \ z₀.primesBelow := by
          rw [← hP_pf]
          exact Nat.mem_primeFactors.mpr ⟨hq, hqP, hP_sq.ne_zero⟩
        exact h q hq_mem hqm
      · intro hcop p hp hpm
        have hpP : p ∣ P_rough := Finset.dvd_prod_of_mem _ hp
        have hpd : p ∣ Nat.gcd m P_rough := Nat.dvd_gcd hpm hpP
        rw [hcop] at hpd
        exact (hP_prime p hp).not_dvd_one hpd
    have hsift_totient :
        ((Finset.Icc 1 P_rough).filter (fun m ↦ ∀ p ∈ z.primesBelow \ z₀.primesBelow, ¬ p ∣ m)).card =
          Nat.totient P_rough := by
      have hfilt1 :
          (Finset.Icc 1 P_rough).filter (fun m ↦ ∀ p ∈ z.primesBelow \ z₀.primesBelow, ¬ p ∣ m) =
            (Finset.Icc 1 P_rough).filter (Nat.Coprime · P_rough) := by
        ext m
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hm, h⟩ ↦ ⟨hm, (hcop_iff m hm).mp h⟩,
          fun ⟨hm, h⟩ ↦ ⟨hm, (hcop_iff m hm).mpr h⟩⟩
      rw [hfilt1, Nat.totient_eq_card_coprime]
      by_cases hP1 : P_rough = 1
      · rw [hP1]
        decide
      · have hP2 : 2 ≤ P_rough := by omega
        congr 1
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        constructor
        · rintro ⟨⟨_, hmP⟩, hcop⟩
          refine ⟨?_, hcop.symm⟩
          by_contra hm_ge
          have heq : m = P_rough := by omega
          subst heq
          rw [Nat.coprime_self] at hcop
          omega
        · rintro ⟨hmP, hcop⟩
          refine ⟨⟨?_, hmP.le⟩, hcop.symm⟩
          by_contra hm0
          have : m = 0 := by omega
          subst this
          rw [Nat.coprime_zero_right] at hcop
          omega
    have htot_rat := Nat.totient_eq_mul_prod_factors P_rough
    have htot_real : (Nat.totient P_rough : ℝ) =
        (P_rough : ℝ) * ∏ p ∈ z.primesBelow \ z₀.primesBelow, (1 - 1 / (p : ℝ)) := by
      have hcast := congr_arg (Rat.cast : ℚ → ℝ) htot_rat
      push_cast at hcast
      rw [hcast, hP_pf]
      congr 1
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [one_div]
    rw [hlow_eq, hsift_totient, htot_real] at hA_lo
    rw [hup_eq, hsift_totient, htot_real] at hA_up
    exact ⟨le_of_mul_le_mul_left hA_lo hP_pos_real, le_of_mul_le_mul_left hA_up hP_pos_real⟩
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-! ### Internal Helpers for `A2_04c2.2` and `A2_04c2.3` -/

private lemma sum_product_sieve_eq (A S₁ S₂ : Finset ℕ)
    (hcop : ∀ d₁ ∈ S₁, ∀ d₂ ∈ S₂, Nat.Coprime d₁ d₂) :
    (∑ m ∈ A, (∑ d₁ ∈ S₁.filter (· ∣ m), (ArithmeticFunction.moebius d₁ : ℝ)) *
        (∑ d₂ ∈ S₂.filter (· ∣ m), (ArithmeticFunction.moebius d₂ : ℝ))) =
      ∑ d₁ ∈ S₁, ∑ d₂ ∈ S₂,
        (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius d₂ : ℝ) *
          ((A.filter (fun m ↦ d₁ * d₂ ∣ m)).card : ℝ) := by
  have hpoint : ∀ m ∈ A,
      (∑ d₁ ∈ S₁.filter (· ∣ m), (ArithmeticFunction.moebius d₁ : ℝ)) *
        (∑ d₂ ∈ S₂.filter (· ∣ m), (ArithmeticFunction.moebius d₂ : ℝ)) =
      ∑ d₁ ∈ S₁, ∑ d₂ ∈ S₂,
        if d₁ * d₂ ∣ m then (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius d₂ : ℝ) else 0 := by
    intro m _
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
    have hdvd_iff : d₁ ∣ m ∧ d₂ ∣ m ↔ d₁ * d₂ ∣ m :=
      ⟨fun ⟨h1, h2⟩ ↦ (hcop d₁ hd₁ d₂ hd₂).mul_dvd_of_dvd_of_dvd h1 h2,
        fun h ↦ ⟨(dvd_mul_right d₁ d₂).trans h, (dvd_mul_left d₂ d₁).trans h⟩⟩
    by_cases h1 : d₁ ∣ m <;> by_cases h2 : d₂ ∣ m
    · have h12 : d₁ * d₂ ∣ m := hdvd_iff.mp ⟨h1, h2⟩
      simp [h1, h2, h12]
    · have h12 : ¬ d₁ * d₂ ∣ m := fun h ↦ h2 (hdvd_iff.mpr h).2
      simp [h1, h2, h12]
    · have h12 : ¬ d₁ * d₂ ∣ m := fun h ↦ h1 (hdvd_iff.mpr h).1
      simp [h1, h2, h12]
    · have h12 : ¬ d₁ * d₂ ∣ m := fun h ↦ h1 (hdvd_iff.mpr h).1
      simp [h1, h2, h12]
  calc (∑ m ∈ A, (∑ d₁ ∈ S₁.filter (· ∣ m), (ArithmeticFunction.moebius d₁ : ℝ)) *
          (∑ d₂ ∈ S₂.filter (· ∣ m), (ArithmeticFunction.moebius d₂ : ℝ)))
    _ = ∑ m ∈ A, ∑ d₁ ∈ S₁, ∑ d₂ ∈ S₂,
          if d₁ * d₂ ∣ m then
            (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius d₂ : ℝ)
          else 0 := Finset.sum_congr rfl hpoint
    _ = ∑ d₁ ∈ S₁, ∑ m ∈ A, ∑ d₂ ∈ S₂,
          if d₁ * d₂ ∣ m then
            (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius d₂ : ℝ)
          else 0 := Finset.sum_comm
    _ = ∑ d₁ ∈ S₁, ∑ d₂ ∈ S₂, ∑ m ∈ A,
          if d₁ * d₂ ∣ m then
            (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius d₂ : ℝ)
          else 0 := by
          refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_comm
    _ = ∑ d₁ ∈ S₁, ∑ d₂ ∈ S₂,
          (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius d₂ : ℝ) *
            ((A.filter (fun m ↦ d₁ * d₂ ∣ m)).card : ℝ) := by
          refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp

private lemma coprime_of_primes_lt_le {z₀ d₁ d₂ : ℕ}
    (h1 : ∀ p ∈ d₁.primeFactors, p < z₀) (h2 : ∀ p ∈ d₂.primeFactors, z₀ ≤ p)
    (hd1 : d₁ ≠ 0) (hd2 : d₂ ≠ 0) : Nat.Coprime d₁ d₂ := by
  refine Nat.coprime_of_dvd fun p hp hp1 hp2 ↦ ?_
  have hp_lt : p < z₀ := h1 p (Nat.mem_primeFactors.mpr ⟨hp, hp1, hd1⟩)
  have hp_ge : z₀ ≤ p := h2 p (Nat.mem_primeFactors.mpr ⟨hp, hp2, hd2⟩)
  omega

/-- **A2_04c2.2 (Decoupled Small/Large Prime Product Sieve Bounds)**:
Separates `z₀`-smooth moduli `d_lo ∈ riLowerSet / riUpperSet D_lo z₀` from `[z₀, z)`-rough
box-quantized moduli `d_hi ∈ riBoxRoughLowerSet / riBoxRoughUpperSet D_hi E z₀ z` for any finite `A`. -/
theorem product_sieve_split_bounds (A : Finset ℕ) (hA : ∀ m ∈ A, 0 < m)
    {D_lo D_hi : ℝ} {E : ℕ → ℝ} {z₀ z : ℕ}
    (hD_lo : 1 ≤ D_lo) (hz₀D : (z₀ : ℝ) ≤ D_lo)
    (hD_hi : 1 ≤ D_hi) (hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ E p)
    (hz₀ : 2 ≤ z₀) (hz : z₀ ≤ z)
    (hzE : ∀ p ∈ z.primesBelow \ z₀.primesBelow, E p ≤ D_hi) :
    ((∑ d_lo ∈ riLowerSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_hi E z₀ z,
        (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
          ((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ)) +
      (∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughLowerSet D_hi E z₀ z,
        (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
          ((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ)) -
      (∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_hi E z₀ z,
        (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
          ((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ)) ≤
      ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)).card : ℝ)) ∧
    (((A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)).card : ℝ) ≤
      ∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_hi E z₀ z,
        (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
          ((A.filter (fun m ↦ d_lo * d_hi ∣ m)).card : ℝ)) := by
  have hrough_all := (riBoxRough_siftedCount_bounds_and_recursion hD_hi hE_ge hz₀ hz hzE).1
  let a : ℕ → ℝ := fun m ↦ if ∀ p ∈ z₀.primesBelow, ¬ p ∣ m then 1 else 0
  let b : ℕ → ℝ := fun m ↦ if ∀ p ∈ z.primesBelow \ z₀.primesBelow, ¬ p ∣ m then 1 else 0
  let La : ℕ → ℝ := fun m ↦ ∑ d ∈ (riLowerSet D_lo z₀).filter (· ∣ m), (ArithmeticFunction.moebius d : ℝ)
  let Ua : ℕ → ℝ := fun m ↦ ∑ d ∈ (riUpperSet D_lo z₀).filter (· ∣ m), (ArithmeticFunction.moebius d : ℝ)
  let Lb : ℕ → ℝ := fun m ↦
    ∑ d ∈ (riBoxRoughLowerSet D_hi E z₀ z).filter (· ∣ m), (ArithmeticFunction.moebius d : ℝ)
  let Ub : ℕ → ℝ := fun m ↦
    ∑ d ∈ (riBoxRoughUpperSet D_hi E z₀ z).filter (· ∣ m), (ArithmeticFunction.moebius d : ℝ)
  have hpoint_ab : ∀ m ∈ A,
      La m * Ub m + Ua m * Lb m - Ua m * Ub m ≤ a m * b m ∧ a m * b m ≤ Ua m * Ub m := by
    intro m hm
    have ha_bounds := ri_siftedCount_bounds ({m} : Finset ℕ) (fun x hx ↦ by
      rw [Finset.mem_singleton.mp hx]; exact hA m hm) hD_lo hz₀D
    have hb_bounds := hrough_all ({m} : Finset ℕ) fun x hx ↦ by
      rw [Finset.mem_singleton.mp hx]; exact hA m hm
    have hLa_eq : (∑ d ∈ riLowerSet D_lo z₀,
        (ArithmeticFunction.moebius d : ℝ) * ((({m} : Finset ℕ).filter (d ∣ ·)).card : ℝ)) = La m := by
      dsimp only [La]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hdm : d ∣ m
      · have hcard : (({m} : Finset ℕ).filter (d ∣ ·)).card = 1 := by
          rw [Finset.filter_singleton, ite_eq_left hdm, Finset.card_singleton]
        rw [hcard, ite_eq_left hdm]; simp
      · have hcard : (({m} : Finset ℕ).filter (d ∣ ·)).card = 0 := by
          rw [Finset.filter_singleton, ite_eq_right hdm, Finset.card_empty]
        rw [hcard, ite_eq_right hdm]; simp
    have hUa_eq : (∑ d ∈ riUpperSet D_lo z₀,
        (ArithmeticFunction.moebius d : ℝ) * ((({m} : Finset ℕ).filter (d ∣ ·)).card : ℝ)) = Ua m := by
      dsimp only [Ua]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hdm : d ∣ m
      · have hcard : (({m} : Finset ℕ).filter (d ∣ ·)).card = 1 := by
          rw [Finset.filter_singleton, ite_eq_left hdm, Finset.card_singleton]
        rw [hcard, ite_eq_left hdm]; simp
      · have hcard : (({m} : Finset ℕ).filter (d ∣ ·)).card = 0 := by
          rw [Finset.filter_singleton, ite_eq_right hdm, Finset.card_empty]
        rw [hcard, ite_eq_right hdm]; simp
    have ha_eq : ((({m} : Finset ℕ).filter (fun x ↦ ∀ p ∈ z₀.primesBelow, ¬ p ∣ x)).card : ℝ) = a m := by
      dsimp only [a]
      by_cases h : ∀ p ∈ z₀.primesBelow, ¬ p ∣ m
      · rw [Finset.filter_singleton, ite_eq_left h, ite_eq_left h, Finset.card_singleton]; simp
      · rw [Finset.filter_singleton, ite_eq_right h, ite_eq_right h, Finset.card_empty]; simp
    have hLb_eq : (∑ d ∈ riBoxRoughLowerSet D_hi E z₀ z,
        (ArithmeticFunction.moebius d : ℝ) * ((({m} : Finset ℕ).filter (d ∣ ·)).card : ℝ)) = Lb m := by
      dsimp only [Lb]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hdm : d ∣ m
      · have hcard : (({m} : Finset ℕ).filter (d ∣ ·)).card = 1 := by
          rw [Finset.filter_singleton, ite_eq_left hdm, Finset.card_singleton]
        rw [hcard, ite_eq_left hdm]; simp
      · have hcard : (({m} : Finset ℕ).filter (d ∣ ·)).card = 0 := by
          rw [Finset.filter_singleton, ite_eq_right hdm, Finset.card_empty]
        rw [hcard, ite_eq_right hdm]; simp
    have hUb_eq : (∑ d ∈ riBoxRoughUpperSet D_hi E z₀ z,
        (ArithmeticFunction.moebius d : ℝ) * ((({m} : Finset ℕ).filter (d ∣ ·)).card : ℝ)) = Ub m := by
      dsimp only [Ub]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hdm : d ∣ m
      · have hcard : (({m} : Finset ℕ).filter (d ∣ ·)).card = 1 := by
          rw [Finset.filter_singleton, ite_eq_left hdm, Finset.card_singleton]
        rw [hcard, ite_eq_left hdm]; simp
      · have hcard : (({m} : Finset ℕ).filter (d ∣ ·)).card = 0 := by
          rw [Finset.filter_singleton, ite_eq_right hdm, Finset.card_empty]
        rw [hcard, ite_eq_right hdm]; simp
    have hb_eq :
        ((({m} : Finset ℕ).filter (fun x ↦ ∀ p ∈ z.primesBelow \ z₀.primesBelow, ¬ p ∣ x)).card : ℝ) = b m := by
      dsimp only [b]
      by_cases h : ∀ p ∈ z.primesBelow \ z₀.primesBelow, ¬ p ∣ m
      · rw [Finset.filter_singleton, ite_eq_left h, ite_eq_left h, Finset.card_singleton]; simp
      · rw [Finset.filter_singleton, ite_eq_right h, ite_eq_right h, Finset.card_empty]; simp
    rw [hLa_eq, hUa_eq, ha_eq] at ha_bounds
    rw [hLb_eq, hUb_eq, hb_eq] at hb_bounds
    have ha_nn : 0 ≤ a m := by dsimp [a]; split_ifs <;> norm_num
    have hb_nn : 0 ≤ b m := by dsimp [b]; split_ifs <;> norm_num
    constructor <;> nlinarith
  have hsift_eq :
      ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)).card : ℝ) = ∑ m ∈ A, a m * b m := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [a, b]
    have hiff : (∀ p ∈ z.primesBelow, ¬ p ∣ m) ↔
        (∀ p ∈ z₀.primesBelow, ¬ p ∣ m) ∧ (∀ p ∈ z.primesBelow \ z₀.primesBelow, ¬ p ∣ m) := by
      constructor
      · intro h
        refine ⟨fun p hp ↦ h p ?_, fun p hp ↦ h p (Finset.mem_sdiff.mp hp).1⟩
        exact Nat.mem_primesBelow.mpr ⟨lt_of_lt_of_le (Nat.mem_primesBelow.mp hp).1 hz,
          (Nat.mem_primesBelow.mp hp).2⟩
      · rintro ⟨h1, h2⟩ p hp
        by_cases hp₀ : p ∈ z₀.primesBelow
        · exact h1 p hp₀
        · exact h2 p (Finset.mem_sdiff.mpr ⟨hp, hp₀⟩)
    by_cases h : ∀ p ∈ z.primesBelow, ¬ p ∣ m
    · have ⟨h1, h2⟩ := hiff.mp h
      rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2]
      ring
    · rw [ite_eq_right h]
      have hnot : ¬ ((∀ p ∈ z₀.primesBelow, ¬ p ∣ m) ∧
          (∀ p ∈ z.primesBelow \ z₀.primesBelow, ¬ p ∣ m)) := fun hc ↦ h (hiff.mpr hc)
      rw [not_and_or] at hnot
      rcases hnot with h1 | h2
      · rw [ite_eq_right h1]; ring
      · rw [ite_eq_right h2]; ring
  have hcop_LU : ∀ d_lo ∈ riLowerSet D_lo z₀, ∀ d_hi ∈ riBoxRoughUpperSet D_hi E z₀ z,
      Nat.Coprime d_lo d_hi := fun d₁ hd₁ d₂ hd₂ ↦ by
    simp only [riLowerSet, Finset.mem_filter, Finset.mem_Icc] at hd₁
    simp only [riBoxRoughUpperSet, riBoxUpperSet, Finset.mem_filter, Finset.mem_Icc] at hd₂
    exact coprime_of_primes_lt_le hd₁.2.2.1 hd₂.2 (by omega) (by omega)
  have hcop_UL : ∀ d_lo ∈ riUpperSet D_lo z₀, ∀ d_hi ∈ riBoxRoughLowerSet D_hi E z₀ z,
      Nat.Coprime d_lo d_hi := fun d₁ hd₁ d₂ hd₂ ↦ by
    simp only [riUpperSet, Finset.mem_filter, Finset.mem_Icc] at hd₁
    simp only [riBoxRoughLowerSet, riBoxLowerSet, Finset.mem_filter, Finset.mem_Icc] at hd₂
    exact coprime_of_primes_lt_le hd₁.2.2.1 hd₂.2 (by omega) (by omega)
  have hcop_UU : ∀ d_lo ∈ riUpperSet D_lo z₀, ∀ d_hi ∈ riBoxRoughUpperSet D_hi E z₀ z,
      Nat.Coprime d_lo d_hi := fun d₁ hd₁ d₂ hd₂ ↦ by
    simp only [riUpperSet, Finset.mem_filter, Finset.mem_Icc] at hd₁
    simp only [riBoxRoughUpperSet, riBoxUpperSet, Finset.mem_filter, Finset.mem_Icc] at hd₂
    exact coprime_of_primes_lt_le hd₁.2.2.1 hd₂.2 (by omega) (by omega)
  have hLU := sum_product_sieve_eq A (riLowerSet D_lo z₀) (riBoxRoughUpperSet D_hi E z₀ z) hcop_LU
  have hUL := sum_product_sieve_eq A (riUpperSet D_lo z₀) (riBoxRoughLowerSet D_hi E z₀ z) hcop_UL
  have hUU := sum_product_sieve_eq A (riUpperSet D_lo z₀) (riBoxRoughUpperSet D_hi E z₀ z) hcop_UU
  rw [hsift_eq, ← hLU, ← hUL, ← hUU]
  constructor
  · have hsum_lo :
        ∑ m ∈ A, (La m * Ub m + Ua m * Lb m - Ua m * Ub m) ≤ ∑ m ∈ A, a m * b m :=
      Finset.sum_le_sum fun m hm ↦ (hpoint_ab m hm).1
    have hsplit_sum :
        ∑ m ∈ A, (La m * Ub m + Ua m * Lb m - Ua m * Ub m) =
          (∑ m ∈ A, La m * Ub m) + (∑ m ∈ A, Ua m * Lb m) - (∑ m ∈ A, Ua m * Ub m) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    exact hsplit_sum ▸ hsum_lo
  · exact Finset.sum_le_sum fun m hm ↦ (hpoint_ab m hm).2

private lemma sum_prod_div_factor (H : ℝ) (S₁ S₂ : Finset ℕ) :
    (∑ d₁ ∈ S₁, ∑ d₂ ∈ S₂,
        (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius d₂ : ℝ) *
          (H / ((d₁ * d₂ : ℕ) : ℝ))) =
      H * (∑ d₁ ∈ S₁, (ArithmeticFunction.moebius d₁ : ℝ) / (d₁ : ℝ)) *
        (∑ d₂ ∈ S₂, (ArithmeticFunction.moebius d₂ : ℝ) / (d₂ : ℝ)) := by
  calc (∑ d₁ ∈ S₁, ∑ d₂ ∈ S₂,
          (ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius d₂ : ℝ) *
            (H / ((d₁ * d₂ : ℕ) : ℝ)))
    _ = ∑ d₁ ∈ S₁, ∑ d₂ ∈ S₂,
          (H * ((ArithmeticFunction.moebius d₁ : ℝ) / (d₁ : ℝ))) *
            ((ArithmeticFunction.moebius d₂ : ℝ) / (d₂ : ℝ)) := by
          refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
          push_cast
          ring
    _ = H * (∑ d₁ ∈ S₁, (ArithmeticFunction.moebius d₁ : ℝ) / (d₁ : ℝ)) *
          (∑ d₂ ∈ S₂, (ArithmeticFunction.moebius d₂ : ℝ) / (d₂ : ℝ)) := by
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- **A2_04c2.3 (Exact Main-Term Factorization for the Small/Large Product Sieve)**:
Identifies the product-sieve `H / (d_lo * d_hi)` sums directly with products of `riMainUpper/Lower`
and `riBoxRoughMainUpper/Lower`. -/
theorem product_sieve_main_term_factorization (H D_lo D_hi : ℝ) (E : ℕ → ℝ) (z₀ z : ℕ) :
    (∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_hi E z₀ z,
        (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
          (H / ((d_lo * d_hi : ℕ) : ℝ)) =
      H * riMainUpper D_lo z₀ * riBoxRoughMainUpper D_hi E z₀ z) ∧
    ((∑ d_lo ∈ riLowerSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_hi E z₀ z,
        (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
          (H / ((d_lo * d_hi : ℕ) : ℝ))) +
      (∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughLowerSet D_hi E z₀ z,
        (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
          (H / ((d_lo * d_hi : ℕ) : ℝ))) -
      (∑ d_lo ∈ riUpperSet D_lo z₀, ∑ d_hi ∈ riBoxRoughUpperSet D_hi E z₀ z,
        (ArithmeticFunction.moebius d_lo : ℝ) * (ArithmeticFunction.moebius d_hi : ℝ) *
          (H / ((d_lo * d_hi : ℕ) : ℝ))) =
      H * (riMainLower D_lo z₀ * riBoxRoughMainUpper D_hi E z₀ z +
           riMainUpper D_lo z₀ * riBoxRoughMainLower D_hi E z₀ z -
           riMainUpper D_lo z₀ * riBoxRoughMainUpper D_hi E z₀ z)) := by
  have hUU := sum_prod_div_factor H (riUpperSet D_lo z₀) (riBoxRoughUpperSet D_hi E z₀ z)
  have hLU := sum_prod_div_factor H (riLowerSet D_lo z₀) (riBoxRoughUpperSet D_hi E z₀ z)
  have hUL := sum_prod_div_factor H (riUpperSet D_lo z₀) (riBoxRoughLowerSet D_hi E z₀ z)
  change _ = H * riMainUpper D_lo z₀ * riBoxRoughMainUpper D_hi E z₀ z at hUU
  change _ = H * riMainLower D_lo z₀ * riBoxRoughMainUpper D_hi E z₀ z at hLU
  change _ = H * riMainUpper D_lo z₀ * riBoxRoughMainLower D_hi E z₀ z at hUL
  refine ⟨hUU, ?_⟩
  rw [hLU, hUL, hUU]
  ring

end Andrica
