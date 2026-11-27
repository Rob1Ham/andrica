import Andrica.QuarterRoughnessTrichotomy
import Andrica.UpperOctaveMultiplicity
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Task `T76` — Unconditional `o(H)` Short-Interval Squarefree Density (`> H / 2`) & `τ(m) ≥ 8` Squarefree Smooth Anatomy

Isolated Neon proof task (`Andrica/Tasks/T76_SquarefreeShortInterval.lean`).
Read `Andrica/QuarterRoughnessTrichotomy.lean` (`T65`), `Andrica/UpperOctaveMultiplicity.lean` (`T71`),
and `Andrica/HyperbolicBinomialEquiv.lean` (`andricaSpan_eq_one_add_natSqrt`) first!

Establishes three unconditional discrete/analytic-elementary theorems on `counterexampleInterval n`:
1. `card_mul_sq_mem_counterexampleInterval_le_one`: For every `n : ℕ` (`7 ≤ nthPrime n`) and `k ≥ 2`,
   at most **one (`≤ 1`)** integer `b` satisfies `k * b ^ 2 ∈ counterexampleInterval n`!
2. `eight_le_card_divisors_of_squarefree_mem_smooth`: For every `n : ℕ` (`7 ≤ nthPrime n`) and every
   `m ∈ andricaSmoothSet n`, `Squarefree m` implies **`8 ≤ m.divisors.card`** (`ω(m) ≥ 3`, `τ(m) ≥ 8`)!
3. `half_span_lt_card_squarefree_of_ge_ten_million`: For every `n : ℕ` with `10000000 ≤ nthPrime n`,
   strictly **more than half** of `counterexampleInterval n` is squarefree
   (`andricaSpan n / 2 < ((counterexampleInterval n).filter Squarefree).card`) — proved 100%
   unconditionally by `B ≈ (2 * p_n)^(1/3)` square-sieve splitting + `36`-inclusion-exclusion + `T76.1`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma not_both_mul_sq_mem {n k b₁ b₂ : ℕ} (hk2 : 2 ≤ k)
    (hlt : b₁ < b₂) (hm1 : k * b₁ ^ 2 ∈ counterexampleInterval n)
    (hm2 : k * b₂ ^ 2 ∈ counterexampleInterval n) : False := by
  set p := nthPrime n
  rw [counterexampleInterval, Finset.mem_Ioc, counterexampleUpper_eq,
    floor_two_mul_sqrt_eq_natSqrt_four_mul] at hm1 hm2
  have hsq_le : (Nat.sqrt (4 * p)) ^ 2 ≤ 4 * p := Nat.sqrt_le' (4 * p)
  have hdiff : k * (2 * b₁ + 1) ≤ Nat.sqrt (4 * p) := by
    have hb : b₁ ^ 2 + (2 * b₁ + 1) ≤ b₂ ^ 2 := by nlinarith
    nlinarith
  have hgt : Nat.sqrt (4 * p) < 2 * k * b₁ := by
    have h4 : (Nat.sqrt (4 * p)) ^ 2 < (2 * k * b₁) ^ 2 := by nlinarith
    exact Nat.lt_of_not_ge fun hle ↦ by
      have hpow : (2 * k * b₁) ^ 2 ≤ (Nat.sqrt (4 * p)) ^ 2 := Nat.pow_le_pow_left hle 2
      omega
  nlinarith

/-- **T76.1 (At-Most-One Large-Square Multiple Per Squarefree Core `k ≥ 2`)**:
For every `n : ℕ` with `7 ≤ nthPrime n` and every `k ≥ 2`, at most one positive integer `b`
satisfies `k * b ^ 2 ∈ counterexampleInterval n`. -/
theorem card_mul_sq_mem_counterexampleInterval_le_one {n k : ℕ}
    (hp7 : 7 ≤ nthPrime n) (hk2 : 2 ≤ k) :
    ((Finset.Icc 1 (Nat.sqrt (nthPrime n) + 1)).filter
        (fun b ↦ k * b ^ 2 ∈ counterexampleInterval n)).card ≤ 1 := by
  have _ := hp7
  refine Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hb₁ hb₂
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · exact absurd (not_both_mul_sq_mem hk2 hlt hb₁.2 hb₂.2) id
  · rfl
  · exact absurd (not_both_mul_sq_mem hk2 hgt hb₂.2 hb₁.2) id

private lemma one_le_primeFactorsList_length {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ k.primeFactorsList.length := by
  have hprod := Nat.prod_primeFactorsList (by omega : k ≠ 0)
  cases h : k.primeFactorsList with
  | nil =>
    rw [h, List.prod_nil] at hprod
    omega
  | cons _ _ =>
    simp

private lemma two_le_primeFactorsList_length_of_not_prime {k : ℕ} (hk : 2 ≤ k) (hnp : ¬ k.Prime) :
    2 ≤ k.primeFactorsList.length := by
  have hprod := Nat.prod_primeFactorsList (by omega : k ≠ 0)
  match h : k.primeFactorsList with
  | [] =>
    rw [h, List.prod_nil] at hprod
    omega
  | [q] =>
    have hq_mem : q ∈ k.primeFactorsList := by simp [h]
    have hq : q.Prime := Nat.prime_of_mem_primeFactorsList hq_mem
    rw [h, List.prod_singleton] at hprod
    exact absurd (hprod ▸ hq) hnp
  | _ :: _ :: _ =>
    simp

/-- **T76.2 (`τ(m) ≥ 8` on Every Squarefree Element of `andricaSmoothSet n` Above `7`)**:
For every `n : ℕ` with `7 ≤ nthPrime n` and every `m ∈ andricaSmoothSet n`, if `Squarefree m`,
then `8 ≤ m.divisors.card`. -/
theorem eight_le_card_divisors_of_squarefree_mem_smooth {n m : ℕ}
    (hp7 : 7 ≤ nthPrime n) (hm : m ∈ andricaSmoothSet n) (hsqf : Squarefree m) :
    8 ≤ m.divisors.card := by
  classical
  set p := nthPrime n
  set s := Nat.sqrt p
  have hmI := hm
  rw [andricaSmoothSet, Finset.mem_filter, counterexampleInterval, Finset.mem_Ioc] at hmI
  have hm0 : m ≠ 0 := by omega
  have hs2 : 2 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hne2 : m ≠ (s + 1) ^ 2 := by
    intro heq
    have hdvd : (s + 1) * (s + 1) ∣ m := by rw [heq, sq]
    have hunit : IsUnit (s + 1) := hsqf (s + 1) hdvd
    rw [Nat.isUnit_iff] at hunit
    omega
  have hlen : 3 ≤ m.primeFactorsList.length := by
    by_cases hne1 : m = s * (s + 1)
    · have hs3 : 3 ≤ s := by
        by_contra hlt
        have : s ≤ 2 := by omega
        nlinarith [hmI.1.1]
      have hperm : (s * (s + 1)).primeFactorsList.Perm
          (s.primeFactorsList ++ (s + 1).primeFactorsList) :=
        Nat.perm_primeFactorsList_mul (by omega) (by omega)
      have hlen_eq : m.primeFactorsList.length =
          s.primeFactorsList.length + (s + 1).primeFactorsList.length := by
        rw [hne1]
        simpa [List.length_append] using hperm.length_eq
      rw [hlen_eq]
      rcases Nat.even_or_odd s with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hs_np : ¬ s.Prime := by
          intro hsp
          have h2eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hsp).mp ⟨k, by omega⟩
          omega
        have h1 := two_le_primeFactorsList_length_of_not_prime (by omega) hs_np
        have h2 := one_le_primeFactorsList_length (by omega : 2 ≤ s + 1)
        omega
      · have hs1_np : ¬ (s + 1).Prime := by
          intro hsp
          have h2eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hsp).mp ⟨k + 1, by omega⟩
          omega
        have h1 := one_le_primeFactorsList_length (by omega : 2 ≤ s)
        have h2 := two_le_primeFactorsList_length_of_not_prime (by omega) hs1_np
        omega
    · exact three_le_primeFactorsList_length_of_mem_smooth hm hne1 hne2
  have hnodup : m.primeFactorsList.Nodup := hsqf.nodup_primeFactorsList
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm0
  match hL : m.primeFactorsList with
  | [] | [_] | [_, _] => simp [hL] at hlen
  | q₁ :: q₂ :: q₃ :: rest =>
    have hq1_mem : q₁ ∈ m.primeFactorsList := by simp [hL]
    have hq2_mem : q₂ ∈ m.primeFactorsList := by simp [hL]
    have hq3_mem : q₃ ∈ m.primeFactorsList := by simp [hL]
    have hq1P : q₁.Prime := Nat.prime_of_mem_primeFactorsList hq1_mem
    have hq2P : q₂.Prime := Nat.prime_of_mem_primeFactorsList hq2_mem
    have hq3P : q₃.Prime := Nat.prime_of_mem_primeFactorsList hq3_mem
    rw [hL, List.nodup_cons, List.nodup_cons] at hnodup
    simp only [List.mem_cons, not_or] at hnodup
    have hq12 : q₁ ≠ q₂ := hnodup.1.1
    have hq13 : q₁ ≠ q₃ := hnodup.1.2.1
    have hq23 : q₂ ≠ q₃ := hnodup.2.1.1
    have hcop12 : q₁.Coprime q₂ := (Nat.coprime_primes hq1P hq2P).mpr hq12
    have hcop13 : q₁.Coprime q₃ := (Nat.coprime_primes hq1P hq3P).mpr hq13
    have hcop23 : q₂.Coprime q₃ := (Nat.coprime_primes hq2P hq3P).mpr hq23
    have hcop1_23 : q₁.Coprime (q₂ * q₃) := hcop12.mul_right hcop13
    have hdvd : q₁ * (q₂ * q₃) ∣ m := by
      rw [hL, List.prod_cons, List.prod_cons, List.prod_cons] at hprod
      exact ⟨rest.prod, by rw [← hprod]; ring⟩
    have hcard_mul : (q₁ * (q₂ * q₃)).divisors.card =
        q₁.divisors.card * (q₂.divisors.card * q₃.divisors.card) := by
      rw [hcop1_23.card_divisors_mul, hcop23.card_divisors_mul]
    have hc1 : q₁.divisors.card = 2 := by
      rw [hq1P.divisors, Finset.card_pair hq1P.ne_one.symm]
    have hc2 : q₂.divisors.card = 2 := by
      rw [hq2P.divisors, Finset.card_pair hq2P.ne_one.symm]
    have hc3 : q₃.divisors.card = 2 := by
      rw [hq3P.divisors, Finset.card_pair hq3P.ne_one.symm]
    have h8 : (q₁ * (q₂ * q₃)).divisors.card = 8 := by
      rw [hcard_mul, hc1, hc2, hc3]
    exact h8 ▸ Finset.card_le_card (Nat.divisors_subset_of_dvd hm0 hdvd)

private lemma card_filter_dvd_counterexampleInterval {n d : ℕ} (hd : 0 < d) :
    ((counterexampleInterval n).filter (fun m ↦ d ∣ m)).card =
      counterexampleUpper n / d - nthPrime n / d := by
  symm
  rw [← Nat.card_Ioc (nthPrime n / d) (counterexampleUpper n / d)]
  refine Finset.card_bij (fun k _ ↦ d * k) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ioc] at hk
    have hpm : nthPrime n < d * k := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hd).mp hk.1
    have hmU : d * k ≤ counterexampleUpper n := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp hk.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpm, hmU⟩, dvd_mul_right d k⟩
  · intro k₁ _ k₂ _ heq
    exact Nat.mul_left_cancel hd heq
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmI, hdvd⟩
    rw [counterexampleInterval, Finset.mem_Ioc] at hmI
    refine ⟨m / d, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hdvd⟩
    · refine (Nat.div_lt_iff_lt_mul hd).mpr ?_
      rw [mul_comm, Nat.mul_div_cancel' hdvd]
      exact hmI.1
    · refine (Nat.le_div_iff_mul_le hd).mpr ?_
      rw [mul_comm, Nat.mul_div_cancel' hdvd]
      exact hmI.2

private lemma div_sub_div_le_real {p H d : ℕ} (hd : 0 < d) :
    (((p + H) / d - p / d : ℕ) : ℝ) ≤ (H : ℝ) / (d : ℝ) + ((d - 1 : ℕ) : ℝ) / (d : ℝ) := by
  have hsub : p / d ≤ (p + H) / d := Nat.div_le_div_right (Nat.le_add_right p H)
  have hmod : d * (p / d) + p % d = p := Nat.div_add_mod p d
  have hmod_lt : p % d < d := Nat.mod_lt p hd
  have hmul : d * ((p + H) / d) ≤ p + H := Nat.mul_div_le (p + H) d
  have hnat : d * ((p + H) / d - p / d) ≤ H + (d - 1) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hreal : (d : ℝ) * (((p + H) / d - p / d : ℕ) : ℝ) ≤ (H : ℝ) + ((d - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  calc
    (((p + H) / d - p / d : ℕ) : ℝ) ≤ ((H : ℝ) + ((d - 1 : ℕ) : ℝ)) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      linarith
    _ = (H : ℝ) / (d : ℝ) + ((d - 1 : ℕ) : ℝ) / (d : ℝ) := by ring

private lemma div_sub_div_le_add_one {p H d : ℕ} (hd : 0 < d) :
    (((p + H) / d - p / d : ℕ) : ℝ) ≤ (H : ℝ) / (d : ℝ) + 1 := by
  have h1 := div_sub_div_le_real (p := p) (H := H) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hle : ((d - 1 : ℕ) : ℝ) / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd_pos]
    exact_mod_cast Nat.sub_le d 1
  linarith

private lemma sum_Icc_five_inv_sub_le (M : ℕ) :
    ∑ j ∈ Finset.Icc 5 M, ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) ≤ 1 / 5 := by
  have hle : ∀ m : ℕ, 5 ≤ m →
      ∑ j ∈ Finset.Icc 5 m, ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) =
        1 / 5 - 1 / ((m + 1 : ℕ) : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hsub : Finset.Icc 5 (m + 1) = insert (m + 1) (Finset.Icc 5 m) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hsub, Finset.sum_insert (by simp), ih]
      push_cast
      ring
  rcases lt_or_ge M 5 with hlt | hge
  · have hemp : Finset.Icc 5 M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    norm_num
  · rw [hle M hge]
    have hpos : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
    linarith

private lemma exists_cube_bracket (m : ℕ) : ∃ B : ℕ, B ^ 3 ≤ m ∧ m < (B + 1) ^ 3 := by
  have hex : ∃ b : ℕ, m < (b + 1) ^ 3 := by
    refine ⟨m, ?_⟩
    have hm1 : m < m + 1 := Nat.lt_succ_self m
    have hm2 : m + 1 ≤ (m + 1) ^ 3 := Nat.le_self_pow (by omega) (m + 1)
    omega
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_cases h0 : Nat.find hex = 0
  · simp [h0]
  · have hmin := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    have hsub : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    rw [hsub] at hmin
    exact Nat.le_of_not_lt hmin

/-- **T76.3 (Unconditional Short-Interval Squarefree Majority `> H / 2` Above `10,000,000`)**:
For every `n : ℕ` with `10000000 ≤ nthPrime n`, strictly more than half of the integers in
`counterexampleInterval n` are squarefree! -/
theorem half_span_lt_card_squarefree_of_ge_ten_million {n : ℕ}
    (hp : 10000000 ≤ nthPrime n) :
    andricaSpan n / 2 < ((counterexampleInterval n).filter Squarefree).card := by
  classical
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set s := Nat.sqrt p
  set I := counterexampleInterval n
  have hU_eq : U = p + H := by
    rw [show U = counterexampleUpper n from rfl, counterexampleUpper_eq]
    unfold H andricaSpan
    omega
  have hI_card : I.card = H := by
    rw [show I = counterexampleInterval n from rfl, card_counterexampleInterval]
    unfold H andricaSpan
    omega
  have hH_eq : H = 1 + Nat.sqrt (4 * p) := andricaSpan_eq_one_add_natSqrt n
  have hH_ge : 6325 ≤ H := by
    have hsqrt : 6324 ≤ Nat.sqrt (4 * p) := Nat.le_sqrt.mpr (by omega)
    omega
  have h4p_lt_H2 : 4 * p < H ^ 2 := by
    have hlt := Nat.lt_succ_sqrt' (4 * p)
    rw [show H = 1 + Nat.sqrt (4 * p) from hH_eq, add_comm 1 _]
    exact hlt
  have hU_lt : U < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
  obtain ⟨B, hB_lower, hB_upper⟩ := exists_cube_bracket (2 * p)
  have hB_ge : 271 ≤ B := by
    by_contra hlt
    have hle : B + 1 ≤ 271 := by omega
    have hpow : (B + 1) ^ 3 ≤ 271 ^ 3 := Nat.pow_le_pow_left hle 3
    omega
  have h23B_lt_H : 23 * B < H := by
    have hsq : (23 * B) ^ 2 < H ^ 2 := by
      have h1 : 529 * B ^ 2 < 542 * B ^ 2 := by nlinarith
      have h2 : 542 * B ^ 2 ≤ 2 * B * B ^ 2 := by nlinarith
      have h3 : 2 * B * B ^ 2 = 2 * B ^ 3 := by ring
      nlinarith
    nlinarith
  have hp7 : 7 ≤ p := by omega
  set E : Finset ℕ := I.filter (fun m ↦ ¬ Squarefree m)
  have hsplit : (I.filter Squarefree).card + E.card = I.card :=
    Finset.card_filter_add_card_filter_not (s := I) Squarefree
  suffices h2E : 2 * E.card < H by omega
  set S23 : Finset ℕ := (I.filter (fun m ↦ 4 ∣ m)) ∪ (I.filter (fun m ↦ 9 ∣ m))
  set S5 : Finset ℕ := I.filter (fun m ↦ 25 ∣ m)
  set S7 : Finset ℕ := I.filter (fun m ↦ 49 ∣ m)
  set Smed : Finset ℕ :=
    (Finset.Icc 5 (B / 2)).biUnion (fun j ↦ I.filter (fun m ↦ (2 * j + 1) ^ 2 ∣ m))
  set Slarge : Finset ℕ :=
    {(s + 1) ^ 2} ∪
      (Finset.Icc 2 (U / (B + 1) ^ 2)).biUnion
        (fun k ↦ ((Finset.Icc 1 (s + 1)).filter (fun b ↦ k * b ^ 2 ∈ I)).image (fun b ↦ k * b ^ 2))
  have hE_sub : E ⊆ S23 ∪ (S5 ∪ (S7 ∪ (Smed ∪ Slarge))) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    rcases hm with ⟨hmI, hm_nsqf⟩
    have hm_pos : 0 < m := by
      have hmI' := hmI
      rw [show I = counterexampleInterval n from rfl, counterexampleInterval, Finset.mem_Ioc] at hmI'
      omega
    have hex_q : ∃ q : ℕ, q.Prime ∧ q * q ∣ m := by
      by_contra hnone
      push Not at hnone
      exact hm_nsqf (Nat.squarefree_iff_prime_squarefree.mpr hnone)
    obtain ⟨q, hqP, hq2m⟩ := hex_q
    by_cases hq2 : q = 2
    · subst hq2
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, hq2m⟩))
    · by_cases hq3 : q = 3
      · subst hq3
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmI, hq2m⟩))
      · by_cases hq5 : q = 5
        · subst hq5
          exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, hq2m⟩))
        · by_cases hq7 : q = 7
          · subst hq7
            exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, hq2m⟩)))
          · rcases le_or_gt q B with hqB | hBq
            · have hq_gt7 : 7 < q := by
                have h2 := hqP.two_le
                have h4 : q ≠ 4 := fun h ↦ by subst h; norm_num at hqP
                have h6 : q ≠ 6 := fun h ↦ by subst h; norm_num at hqP
                omega
              have hq_odd : q % 2 = 1 := by
                rcases Nat.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
                · have h2eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqP).mp ⟨t, by omega⟩
                  omega
                · omega
              set j := q / 2
              have hj_eq : 2 * j + 1 = q := by omega
              have hj_ne4 : j ≠ 4 := by
                intro h4
                rw [h4] at hj_eq
                norm_num at hj_eq
                subst hj_eq
                norm_num at hqP
              have hj5 : 5 ≤ j := by omega
              have hjB : j ≤ B / 2 := by omega
              refine Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_union_left _ ?_)))
              refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj5, hjB⟩, ?_⟩
              refine Finset.mem_filter.mpr ⟨hmI, ?_⟩
              rw [hj_eq, sq]
              exact hq2m
            · refine Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_union_right _ ?_)))
              have hq2_dvd : q ^ 2 ∣ m := by simpa [sq] using hq2m
              have hm_le_U : m ≤ U := by
                have hmI' := hmI
                rw [show I = counterexampleInterval n from rfl, counterexampleInterval,
                  Finset.mem_Ioc] at hmI'
                exact hmI'.2
              have hq_le_s1 : q ≤ s + 1 := by
                have hq2_le_m : q ^ 2 ≤ m := Nat.le_of_dvd hm_pos hq2_dvd
                by_contra hlt
                have hs2_le : s + 2 ≤ q := by omega
                have hpow : (s + 2) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hs2_le 2
                omega
              set k := m / q ^ 2
              have hmul : k * q ^ 2 = m := Nat.div_mul_cancel hq2_dvd
              have hk_pos : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd hm_pos hq2_dvd) (sq_pos_of_pos hqP.pos)
              rcases eq_or_lt_of_le hk_pos with hk1 | hk2
              · have hsq_m : IsSquare m := by
                  rw [← hmul, ← hk1, one_mul, sq]
                  exact IsSquare.mul_self q
                have hm_eq := (sqrt_succ_sq_mem_and_unique_sq n).2 m hmI hsq_m
                exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hm_eq)
              · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, ?_⟩, ?_⟩)
                · refine (Nat.le_div_iff_mul_le (by positivity : 0 < (B + 1) ^ 2)).mpr ?_
                  have hBq1 : B + 1 ≤ q := hBq
                  have hpow : (B + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hBq1 2
                  calc
                    k * (B + 1) ^ 2 ≤ k * q ^ 2 := Nat.mul_le_mul_left k hpow
                    _ = m := hmul
                    _ ≤ U := hm_le_U
                · refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                    ⟨hqP.pos, hq_le_s1⟩, hmul.symm ▸ hmI⟩, hmul⟩
  -- Cardinality bounds on each piece
  have hU_eq' : counterexampleUpper n = p + H := hU_eq
  have hS23_card : (S23.card : ℝ) ≤ (H : ℝ) / 3 + 3 := by
    have hinter : (I.filter (fun m ↦ 4 ∣ m)) ∩ (I.filter (fun m ↦ 9 ∣ m)) =
        I.filter (fun m ↦ 36 ∣ m) := by
      ext m
      simp only [Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hmI, h4⟩, _, h9⟩
        exact ⟨hmI, (show Nat.Coprime 4 9 by norm_num).mul_dvd_of_dvd_of_dvd h4 h9⟩
      · rintro ⟨hmI, h36⟩
        exact ⟨⟨hmI, dvd_trans (by norm_num) h36⟩, ⟨hmI, dvd_trans (by norm_num) h36⟩⟩
    have hunion := Finset.card_union_add_card_inter
      (I.filter (fun m ↦ 4 ∣ m)) (I.filter (fun m ↦ 9 ∣ m))
    rw [hinter, card_filter_dvd_counterexampleInterval (by omega),
      card_filter_dvd_counterexampleInterval (by omega),
      card_filter_dvd_counterexampleInterval (by omega), hU_eq'] at hunion
    have h4R : ((((p + H) / 4 - p / 4 : ℕ) : ℝ)) ≤ (H : ℝ) / 4 + 3 / 4 := by
      simpa using div_sub_div_le_real (p := p) (H := H) (d := 4) (by omega)
    have h9R : ((((p + H) / 9 - p / 9 : ℕ) : ℝ)) ≤ (H : ℝ) / 9 + 8 / 9 := by
      simpa using div_sub_div_le_real (p := p) (H := H) (d := 9) (by omega)
    have h36R : (H : ℝ) / 36 - 35 / 36 ≤ ((((p + H) / 36 - p / 36 : ℕ) : ℝ)) := by
      have hdivU : p + H < 36 * ((p + H) / 36) + 36 := by
        have hdm := Nat.div_add_mod (p + H) 36
        have hml := Nat.mod_lt (p + H) (by omega : 0 < 36)
        omega
      have hdivp : 36 * (p / 36) ≤ p := Nat.mul_div_le p 36
      have hsub36 : p / 36 ≤ (p + H) / 36 := Nat.div_le_div_right (Nat.le_add_right p H)
      have hnat : H ≤ 36 * ((p + H) / 36 - p / 36) + 35 := by
        rw [Nat.mul_sub_left_distrib]
        omega
      have hreal : (H : ℝ) ≤ 36 * ((((p + H) / 36 - p / 36 : ℕ) : ℝ)) + 35 := by
        exact_mod_cast hnat
      linarith
    have hunionR : (S23.card : ℝ) + ((((p + H) / 36 - p / 36 : ℕ) : ℝ)) =
        ((((p + H) / 4 - p / 4 : ℕ) : ℝ)) + ((((p + H) / 9 - p / 9 : ℕ) : ℝ)) := by
      exact_mod_cast hunion
    linarith
  have hS5_card : (S5.card : ℝ) ≤ (H : ℝ) / 25 + 1 := by
    rw [show S5 = I.filter (fun m ↦ 25 ∣ m) from rfl,
      card_filter_dvd_counterexampleInterval (by omega), hU_eq']
    exact div_sub_div_le_add_one (by omega)
  have hS7_card : (S7.card : ℝ) ≤ (H : ℝ) / 49 + 1 := by
    rw [show S7 = I.filter (fun m ↦ 49 ∣ m) from rfl,
      card_filter_dvd_counterexampleInterval (by omega), hU_eq']
    exact div_sub_div_le_add_one (by omega)
  have hSmed_card : (Smed.card : ℝ) ≤ (H : ℝ) / 20 + (B : ℝ) / 2 := by
    have hbi : Smed.card ≤
        ∑ j ∈ Finset.Icc 5 (B / 2), (I.filter (fun m ↦ (2 * j + 1) ^ 2 ∣ m)).card :=
      Finset.card_biUnion_le
    have hbiR : (Smed.card : ℝ) ≤
        ∑ j ∈ Finset.Icc 5 (B / 2), ((I.filter (fun m ↦ (2 * j + 1) ^ 2 ∣ m)).card : ℝ) := by
      exact_mod_cast hbi
    have hterm : ∑ j ∈ Finset.Icc 5 (B / 2), ((I.filter (fun m ↦ (2 * j + 1) ^ 2 ∣ m)).card : ℝ) ≤
        ∑ j ∈ Finset.Icc 5 (B / 2),
          ((H : ℝ) / 4 * ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) + 1) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hd_pos : 0 < (2 * j + 1) ^ 2 := by positivity
      rw [card_filter_dvd_counterexampleInterval hd_pos, hU_eq']
      have h1 := div_sub_div_le_add_one (p := p) (H := H) hd_pos
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hcomp : (1 : ℝ) / (((2 * j + 1) ^ 2 : ℕ) : ℝ) ≤
          (1 / 4 : ℝ) * ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
        have hdiff : (1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) =
            1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring
        rw [hdiff]
        have hmul_le : 4 * ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) ≤ (((2 * j + 1) ^ 2 : ℕ) : ℝ) := by
          push_cast
          nlinarith
        have hpos_lhs : (0 : ℝ) < 4 * ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by positivity
        calc
          (1 : ℝ) / (((2 * j + 1) ^ 2 : ℕ) : ℝ) ≤ 1 / (4 * ((j : ℝ) * ((j + 1 : ℕ) : ℝ))) :=
            one_div_le_one_div_of_le hpos_lhs hmul_le
          _ = (1 / 4 : ℝ) * (1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ))) := by ring
      have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
      calc
        (((p + H) / (2 * j + 1) ^ 2 - p / (2 * j + 1) ^ 2 : ℕ) : ℝ) ≤
            (H : ℝ) / (((2 * j + 1) ^ 2 : ℕ) : ℝ) + 1 := h1
        _ = (H : ℝ) * (1 / (((2 * j + 1) ^ 2 : ℕ) : ℝ)) + 1 := by ring
        _ ≤ (H : ℝ) * ((1 / 4 : ℝ) * ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ))) + 1 := by
          gcongr
        _ = (H : ℝ) / 4 * ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) + 1 := by ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at hterm
    have htele := sum_Icc_five_inv_sub_le (B / 2)
    have hcard_Icc : ((Finset.Icc 5 (B / 2)).card : ℝ) ≤ (B : ℝ) / 2 := by
      rw [Nat.card_Icc]
      have h1 : B / 2 + 1 - 5 ≤ B / 2 := by omega
      have h2 : ((B / 2 : ℕ) : ℝ) ≤ (B : ℝ) / 2 := by
        have : 2 * (B / 2) ≤ B := by omega
        have : (2 : ℝ) * ((B / 2 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast this
        linarith
      have h3 : ((B / 2 + 1 - 5 : ℕ) : ℝ) ≤ ((B / 2 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    nlinarith
  have hSlarge_card : (Slarge.card : ℝ) ≤ 1 + (U : ℝ) / (((B + 1) ^ 2 : ℕ) : ℝ) := by
    have h1 : Slarge.card ≤ 1 + (Finset.Icc 2 (U / (B + 1) ^ 2)).card := by
      refine (Finset.card_union_le _ _).trans ?_
      refine Nat.add_le_add (Finset.card_singleton _).le (Finset.card_biUnion_le.trans ?_)
      calc
        ∑ k ∈ Finset.Icc 2 (U / (B + 1) ^ 2),
            (((Finset.Icc 1 (s + 1)).filter (fun b ↦ k * b ^ 2 ∈ I)).image (fun b ↦ k * b ^ 2)).card
          ≤ ∑ k ∈ Finset.Icc 2 (U / (B + 1) ^ 2),
              ((Finset.Icc 1 (s + 1)).filter (fun b ↦ k * b ^ 2 ∈ I)).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ ≤ ∑ _k ∈ Finset.Icc 2 (U / (B + 1) ^ 2), 1 := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            exact card_mul_sq_mem_counterexampleInterval_le_one hp7 hk.1
        _ = (Finset.Icc 2 (U / (B + 1) ^ 2)).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : (Finset.Icc 2 (U / (B + 1) ^ 2)).card ≤ U / (B + 1) ^ 2 := by
      generalize U / (B + 1) ^ 2 = d
      rw [Nat.card_Icc]
      omega
    have h3 : ((U / (B + 1) ^ 2 : ℕ) : ℝ) ≤ (U : ℝ) / (((B + 1) ^ 2 : ℕ) : ℝ) := by
      have hmul : (B + 1) ^ 2 * (U / (B + 1) ^ 2) ≤ U := Nat.mul_div_le U ((B + 1) ^ 2)
      have hmulR : (((B + 1) ^ 2 : ℕ) : ℝ) * ((U / (B + 1) ^ 2 : ℕ) : ℝ) ≤ (U : ℝ) := by
        exact_mod_cast hmul
      have hpos : (0 : ℝ) < (((B + 1) ^ 2 : ℕ) : ℝ) := by positivity
      exact (le_div_iff₀' hpos).mpr hmulR
    have h12 : (Slarge.card : ℝ) ≤ 1 + ((U / (B + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1.trans (Nat.add_le_add_left h2 1)
    linarith
  have hU_bound : (U : ℝ) / (((B + 1) ^ 2 : ℕ) : ℝ) ≤
      ((B : ℝ) + 1) / 2 + (H : ℝ) / 73984 := by
    have hB1_pos : (0 : ℝ) < (((B + 1) ^ 2 : ℕ) : ℝ) := by positivity
    have hp_bound : (p : ℝ) / (((B + 1) ^ 2 : ℕ) : ℝ) ≤ ((B : ℝ) + 1) / 2 := by
      have h2p : 2 * (p : ℝ) ≤ (((B + 1) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hB_upper.le
      push_cast at h2p
      rw [div_le_div_iff₀ hB1_pos (by norm_num : (0 : ℝ) < 2)]
      push_cast
      linarith
    have hH_bound : (H : ℝ) / (((B + 1) ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) / 73984 := by
      have h73984 : (73984 : ℝ) ≤ (((B + 1) ^ 2 : ℕ) : ℝ) := by
        have : 272 ^ 2 ≤ (B + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        exact_mod_cast this
      have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
      exact div_le_div_of_nonneg_left hH0 (by norm_num) h73984
    have hU_split : (U : ℝ) / (((B + 1) ^ 2 : ℕ) : ℝ) =
        (p : ℝ) / (((B + 1) ^ 2 : ℕ) : ℝ) + (H : ℝ) / (((B + 1) ^ 2 : ℕ) : ℝ) := by
      rw [hU_eq]
      push_cast
      ring
    linarith
  have hE_le : (E.card : ℝ) ≤
      (S23.card : ℝ) + (S5.card : ℝ) + (S7.card : ℝ) + (Smed.card : ℝ) + (Slarge.card : ℝ) := by
    have h1 : E.card ≤ S23.card + S5.card + S7.card + Smed.card + Slarge.card := by
      refine (Finset.card_le_card hE_sub).trans ?_
      have hu1 := Finset.card_union_le S23 (S5 ∪ (S7 ∪ (Smed ∪ Slarge)))
      have hu2 := Finset.card_union_le S5 (S7 ∪ (Smed ∪ Slarge))
      have hu3 := Finset.card_union_le S7 (Smed ∪ Slarge)
      have hu4 := Finset.card_union_le Smed Slarge
      omega
    exact_mod_cast h1
  have hB_real : (B : ℝ) < (H : ℝ) / 23 := by
    have h : 23 * (B : ℝ) < (H : ℝ) := by exact_mod_cast h23B_lt_H
    linarith
  have hH_real : (6325 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge
  have h2E_real : 2 * (E.card : ℝ) < (H : ℝ) := by linarith
  exact_mod_cast h2E_real

end Andrica
