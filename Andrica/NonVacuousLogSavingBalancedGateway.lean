import Andrica.DisjointWindowBalancedSemiprimeReduction
import Andrica.AllScaleSawtoothAndDisjointCofactors

/-!
# All-`n` 4-Way `Wheel-210` Partition, `1D` `biUnion` Reduction & Non-Vacuous Gateway `3U'` (`T139`)

Upgrades `Gateway 3U` (`T137.3`) to the **non-vacuous PNT-scale Gateway `3U'`**
(`≤ card(I_n^{210}) - ε * H / log p_n`, true for every `0 < ε < 1` under short-interval PNT because
`OverlappingBalanced` is `O(H / (log p_n)^2)` by `T137.2`):
1. `card_wheel210_eq_primes_add_unbalanced_add_disjoint_add_overlapping`:
   Exact unconditional all-`n` (`11 ≤ nthPrime n`, `11 ≤ d ≤ p_n / H + 1`, `U_n < d ^ 3`) 4-way partition of
   `(counterexampleInterval n).filter (Nat.Coprime · 210)` into primes + unbalanced composites + disjoint-window
   balanced semiprimes + overlapping-octave balanced semiprimes.
2. `card_primes_and_multiples_biUnion_disjoint_cofactor_windows`:
   Exact `1D` `Finset.biUnion` reduction for both prime counts and `k`-divisible counts across pairwise
   disjoint cofactor windows `q₁ ≤ nthPrime n / andricaSpan n`.
3. `exists_log_saving_disjoint_window_balanced_semiprime_gateway`:
   **Endgame Gateway `3U'`** (`100%` GRH-free, non-vacuous at `H / log p_n` scale).
-/

namespace Andrica

private lemma coprime_210_of_prime_ge_11_t139 {q : ℕ} (hq : q.Prime) (hq11 : 11 ≤ q) :
    Nat.Coprime q 210 := by
  refine hq.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
  have h210 : (210 : ℕ) = 2 * (3 * (5 * 7)) := by norm_num
  rw [h210] at hdvd
  rcases hq.dvd_mul.mp hdvd with h2 | hdvd
  · have := Nat.le_of_dvd (by norm_num) h2; omega
  · rcases hq.dvd_mul.mp hdvd with h3 | hdvd
    · have := Nat.le_of_dvd (by norm_num) h3; omega
    · rcases hq.dvd_mul.mp hdvd with h5 | h7
      · have := Nat.le_of_dvd (by norm_num) h5; omega
      · have := Nat.le_of_dvd (by norm_num) h7; omega

private lemma div_span_le_sqrt_upper_t139 (n : ℕ) :
    nthPrime n / andricaSpan n ≤ Nat.sqrt (counterexampleUpper n) := by
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  refine Nat.le_sqrt'.mpr ?_
  have hH_eq : H = 1 + Nat.sqrt (4 * p) := andricaSpan_eq_one_add_natSqrt n
  have h4p_lt_H2 : 4 * p < H ^ 2 := by
    rw [hH_eq, add_comm]
    exact Nat.lt_succ_sqrt' (4 * p)
  have hp_le_U : p ≤ U := by
    dsimp only [U, p]
    rw [counterexampleUpper_eq]
    omega
  by_cases hq0 : p / H = 0
  · simp [hq0]
  · have hq_pos : 0 < p / H := Nat.pos_of_ne_zero hq0
    have hmul : (p / H) * H ≤ p := Nat.div_mul_le_self p H
    have hsq_mul : (p / H) ^ 2 * H ^ 2 ≤ p ^ 2 := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hmul 2
    have h4p_pos : 0 < 4 * p := by
      have hp2 : 2 ≤ p := two_le_nthPrime n
      omega
    have hlt : (p / H) ^ 2 * (4 * p) < p ^ 2 := by
      have h1 : (p / H) ^ 2 * (4 * p) < (p / H) ^ 2 * H ^ 2 :=
        Nat.mul_lt_mul_of_pos_left h4p_lt_H2 (sq_pos_of_pos hq_pos)
      omega
    have hle_p : (p / H) ^ 2 ≤ p := by nlinarith
    omega

private lemma exists_balanced_prime_mul_eq_of_not_prime_t139 {n m d : ℕ}
    (hm : m ∈ counterexampleInterval n) (hm_not_prime : ¬ m.Prime)
    (hd : 2 ≤ d) (hcube : counterexampleUpper n < d ^ 3) (hrough : d ≤ m.minFac) :
    ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ d ≤ q₁ ∧ q₁ ≤ q₂ ∧
      q₁ ≤ Nat.sqrt (counterexampleUpper n) ∧ q₁ * q₂ = m := by
  have hlen : m.primeFactorsList.length ≤ 2 :=
    primeFactorsList_length_le_two_of_cube_gt hm hcube hrough
  have hmI := hm
  rw [counterexampleInterval, Finset.mem_Ioc] at hmI
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hm0 : m ≠ 0 := by omega
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm0
  match hL : m.primeFactorsList with
  | [] =>
    rw [hL, List.prod_nil] at hprod
    omega
  | [q] =>
    have hq_mem : q ∈ m.primeFactorsList := by simp [hL]
    have hqP : q.Prime := Nat.prime_of_mem_primeFactorsList hq_mem
    rw [hL, List.prod_singleton] at hprod
    exact False.elim (hm_not_prime (hprod ▸ hqP))
  | [a, b] =>
    have ha_mem : a ∈ m.primeFactorsList := by simp [hL]
    have hb_mem : b ∈ m.primeFactorsList := by simp [hL]
    have haP : a.Prime := Nat.prime_of_mem_primeFactorsList ha_mem
    have hbP : b.Prime := Nat.prime_of_mem_primeFactorsList hb_mem
    have ha_ge : d ≤ a :=
      le_trans hrough (Nat.minFac_le_of_dvd haP.two_le (hprod ▸ List.dvd_prod ha_mem))
    have hb_ge : d ≤ b :=
      le_trans hrough (Nat.minFac_le_of_dvd hbP.two_le (hprod ▸ List.dvd_prod hb_mem))
    have hab : a * b = m := by
      rw [hL] at hprod
      simpa using hprod
    rcases le_total a b with hle | hle
    · refine ⟨a, b, haP, hbP, ha_ge, hle, ?_, hab⟩
      exact Nat.le_sqrt'.mpr (by nlinarith)
    · refine ⟨b, a, hbP, haP, hb_ge, hle, ?_, by rw [mul_comm, hab]⟩
      exact Nat.le_sqrt'.mpr (by nlinarith)
  | _ :: _ :: _ :: _ =>
    simp [hL] at hlen

/-- **T139.1 (Exact All-`n` 4-Way `Wheel-210` Prime + Unbalanced + Disjoint/Overlapping Semiprime Partition)**:
Holds unconditionally for all `n, d` with `11 ≤ nthPrime n`, `11 ≤ d ≤ nthPrime n`,
`d ≤ nthPrime n / andricaSpan n + 1`, and `U_n < d ^ 3` (whether or not `AndricaAt n` holds). -/
theorem card_wheel210_eq_primes_add_unbalanced_add_disjoint_add_overlapping
    {n d : ℕ} (hp11 : 11 ≤ nthPrime n) (hd11 : 11 ≤ d) (hdp : d ≤ nthPrime n)
    (hd_div : d ≤ nthPrime n / andricaSpan n + 1)
    (hcube : counterexampleUpper n < d ^ 3) :
    ((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210)).card =
      ((counterexampleInterval n).filter Nat.Prime).card +
      ((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210 ∧ m.minFac < d)).card +
      (∑ q₁ ∈ (Finset.Icc d (nthPrime n / andricaSpan n)).filter Nat.Prime,
        ((Finset.Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁)).filter Nat.Prime).card) +
      (((Finset.Ioc (nthPrime n / andricaSpan n) (Nat.sqrt (counterexampleUpper n))).filter Nat.Prime).sigma
        (fun q₁ ↦ (Finset.Ioc (max (q₁ - 1) (nthPrime n / q₁))
          (counterexampleUpper n / q₁)).filter Nat.Prime)).card := by
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  let S210 := (counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210)
  have hsplit_prime := Finset.card_filter_add_card_filter_not (s := S210) Nat.Prime
  have hS_prime : S210.filter Nat.Prime = (counterexampleInterval n).filter Nat.Prime := by
    ext m
    simp only [S210, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hmI, _⟩, hmP⟩
      exact ⟨hmI, hmP⟩
    · rintro ⟨hmI, hmP⟩
      have hmI' := hmI
      rw [counterexampleInterval, Finset.mem_Ioc] at hmI'
      exact ⟨⟨hmI, coprime_210_of_prime_ge_11_t139 hmP (by omega)⟩, hmP⟩
  let S_comp := S210.filter (fun m ↦ ¬ m.Prime)
  have hsplit_rough := Finset.card_filter_add_card_filter_not (s := S_comp) (fun m ↦ m.minFac < d)
  have hS_unbal :
      S_comp.filter (fun m ↦ m.minFac < d) =
        (counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210 ∧ m.minFac < d) := by
    ext m
    simp only [S_comp, S210, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hmI, hcop⟩, _⟩, hmf⟩
      exact ⟨hmI, hcop, hmf⟩
    · rintro ⟨hmI, hcop, hmf⟩
      have hm_not_prime : ¬ m.Prime := by
        intro hmP
        have hmI' := hmI
        rw [counterexampleInterval, Finset.mem_Ioc] at hmI'
        rw [hmP.minFac_eq] at hmf
        omega
      exact ⟨⟨⟨hmI, hcop⟩, hm_not_prime⟩, hmf⟩
  let P_all := (Finset.Icc d (Nat.sqrt U)).filter Nat.Prime
  let A : ℕ → Finset ℕ :=
    fun q₁ ↦ (Finset.Ioc (max (q₁ - 1) (p / q₁)) (U / q₁)).filter Nat.Prime
  have hbal_card : (S_comp.filter (fun m ↦ ¬ m.minFac < d)).card = (P_all.sigma A).card := by
    symm
    refine Finset.card_bij (fun x _ ↦ x.1 * x.2) ?_ ?_ ?_
    · rintro ⟨q₁, q₂⟩ hx
      simp only [P_all, A, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_Ioc] at hx
      rcases hx with ⟨⟨⟨hq1_ge, _⟩, hq1P⟩, ⟨⟨hq2_gt, hq2_le⟩, hq2P⟩⟩
      have hq1_le_q2 : q₁ ≤ q₂ := by
        have := lt_of_le_of_lt (le_max_left _ _) hq2_gt
        omega
      have hp_lt : p < q₂ * q₁ :=
        (Nat.div_lt_iff_lt_mul hq1P.pos).mp (lt_of_le_of_lt (le_max_right _ _) hq2_gt)
      have hq2_le_U : q₂ * q₁ ≤ U := (Nat.le_div_iff_mul_le hq1P.pos).mp hq2_le
      have hmemI : q₁ * q₂ ∈ counterexampleInterval n := by
        rw [counterexampleInterval, Finset.mem_Ioc]
        exact ⟨by nlinarith, by nlinarith⟩
      have hcop : Nat.Coprime (q₁ * q₂) 210 :=
        (coprime_210_of_prime_ge_11_t139 hq1P (by omega)).mul_left
          (coprime_210_of_prime_ge_11_t139 hq2P (by omega))
      have hnotP : ¬ (q₁ * q₂).Prime := Nat.not_prime_mul (by omega) (by omega)
      have hrough : ¬ (q₁ * q₂).minFac < d := by
        have hne1 : q₁ * q₂ ≠ 1 := by nlinarith
        have hmfP : (q₁ * q₂).minFac.Prime := Nat.minFac_prime hne1
        have hmf_dvd : (q₁ * q₂).minFac ∣ q₁ * q₂ := Nat.minFac_dvd (q₁ * q₂)
        rcases hmfP.dvd_mul.mp hmf_dvd with h1 | h2
        · rcases hq1P.eq_one_or_self_of_dvd _ h1 with h | h
          · exact False.elim (hmfP.ne_one h)
          · omega
        · rcases hq2P.eq_one_or_self_of_dvd _ h2 with h | h
          · exact False.elim (hmfP.ne_one h)
          · omega
      simp only [S_comp, S210, Finset.mem_filter]
      exact ⟨⟨⟨hmemI, hcop⟩, hnotP⟩, hrough⟩
    · rintro ⟨q₁, q₂⟩ hx₁ ⟨q₁', q₂'⟩ hx₂ hmul
      simp only [P_all, A, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_Ioc] at hx₁ hx₂
      rcases hx₁ with ⟨⟨⟨hq1_ge, _⟩, hq1P⟩, ⟨⟨hq2_gt, _⟩, hq2P⟩⟩
      rcases hx₂ with ⟨⟨⟨hq1'_ge, _⟩, hq1'P⟩, ⟨⟨hq2'_gt, _⟩, hq2'P⟩⟩
      have h12 : q₁ ≤ q₂ := by
        have := lt_of_le_of_lt (le_max_left _ _) hq2_gt
        omega
      have h12' : q₁' ≤ q₂' := by
        have := lt_of_le_of_lt (le_max_left _ _) hq2'_gt
        omega
      dsimp only at hmul
      have hq1_le_q1' : q₁' ≤ q₁ := by
        have hdvd : q₁ ∣ q₁' * q₂' := ⟨q₂, hmul.symm⟩
        rcases hq1P.dvd_mul.mp hdvd with h1 | h2
        · rcases hq1'P.eq_one_or_self_of_dvd _ h1 with h | h
          · exact False.elim (hq1P.ne_one h)
          · omega
        · rcases hq2'P.eq_one_or_self_of_dvd _ h2 with h | h
          · exact False.elim (hq1P.ne_one h)
          · omega
      have hq1'_le_q1 : q₁ ≤ q₁' := by
        have hdvd : q₁' ∣ q₁ * q₂ := ⟨q₂', hmul⟩
        rcases hq1'P.dvd_mul.mp hdvd with h1 | h2
        · rcases hq1P.eq_one_or_self_of_dvd _ h1 with h | h
          · exact False.elim (hq1'P.ne_one h)
          · omega
        · rcases hq2P.eq_one_or_self_of_dvd _ h2 with h | h
          · exact False.elim (hq1'P.ne_one h)
          · omega
      have hq1_eq : q₁ = q₁' := le_antisymm hq1'_le_q1 hq1_le_q1'
      have hq2_eq : q₂ = q₂' := by
        subst hq1_eq
        exact Nat.mul_left_cancel hq1P.pos hmul
      exact Sigma.ext hq1_eq (heq_of_eq hq2_eq)
    · intro m hm
      simp only [S_comp, S210, Finset.mem_filter] at hm
      rcases hm with ⟨⟨⟨hmI, _⟩, hm_not_prime⟩, hrough⟩
      rcases exists_balanced_prime_mul_eq_of_not_prime_t139 hmI hm_not_prime (by omega) hcube
          (by omega) with
        ⟨q₁, q₂, hq1P, hq2P, hq1_ge, hq1_le_q2, hq1_sqrt, hmul⟩
      have hmI' := hmI
      rw [counterexampleInterval, Finset.mem_Ioc] at hmI'
      refine ⟨⟨q₁, q₂⟩, ?_, hmul⟩
      simp only [P_all, A, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      refine ⟨⟨⟨hq1_ge, hq1_sqrt⟩, hq1P⟩, ⟨⟨max_lt_iff.mpr ⟨?_, ?_⟩, ?_⟩, hq2P⟩⟩
      · omega
      · exact (Nat.div_lt_iff_lt_mul hq1P.pos).mpr (by nlinarith)
      · exact (Nat.le_div_iff_mul_le hq1P.pos).mpr (by nlinarith)
  set P_disj := (Finset.Icc d (p / H)).filter Nat.Prime
  set P_over := (Finset.Ioc (p / H) (Nat.sqrt U)).filter Nat.Prime
  have hdiv_le_sqrt : p / H ≤ Nat.sqrt U := div_span_le_sqrt_upper_t139 n
  have hP_split : P_all = P_disj ∪ P_over := by
    ext q₁
    simp only [P_all, P_disj, P_over, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
      Finset.mem_union]
    have hIcc : (d ≤ q₁ ∧ q₁ ≤ Nat.sqrt U) ↔
        (d ≤ q₁ ∧ q₁ ≤ p / H) ∨ (p / H < q₁ ∧ q₁ ≤ Nat.sqrt U) := by omega
    tauto
  have hP_disj : Disjoint P_disj P_over := by
    rw [Finset.disjoint_left]
    intro q₁ h1 h2
    simp only [P_disj, P_over, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hbal_split :
      (P_all.sigma A).card =
        (∑ q₁ ∈ P_disj, (A q₁).card) + (P_over.sigma A).card := by
    rw [Finset.card_sigma, hP_split, Finset.sum_union hP_disj, Finset.card_sigma]
  have hdisj_rewrite :
      (∑ q₁ ∈ P_disj, (A q₁).card) =
        ∑ q₁ ∈ P_disj, ((Finset.Ioc (p / q₁) (U / q₁)).filter Nat.Prime).card := by
    refine Finset.sum_congr rfl fun q₁ hq1 ↦ ?_
    simp only [P_disj, Finset.mem_filter, Finset.mem_Icc] at hq1
    have hq1_ge1 : 1 ≤ q₁ := by omega
    have hmax := max_pred_div_eq_div_of_le_div_span hq1_ge1 hq1.1.2
    dsimp only [A]
    rw [hmax]
  rw [← hsplit_prime, hS_prime, ← hsplit_rough, hS_unbal, hbal_card, hbal_split, hdisj_rewrite]
  dsimp only [S210, S_comp, P_over, P_disj, A, p, U, H]
  omega

private lemma card_Ioc_filter_dvd_t139 {A B k : ℕ} (hk : 1 ≤ k) :
    ((Finset.Ioc A B).filter (fun m ↦ k ∣ m)).card = B / k - A / k := by
  rw [← Nat.card_Ioc (A / k) (B / k)]
  symm
  refine Finset.card_bij (fun j _ ↦ k * j) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Ioc] at hj
    rw [Finset.mem_filter, Finset.mem_Ioc]
    have hA_lt : A < k * j := by
      have h1 : A < k * (A / k + 1) := Nat.lt_mul_div_succ A hk
      have h2 : k * (A / k + 1) ≤ k * j := Nat.mul_le_mul_left k hj.1
      omega
    have hB_le : k * j ≤ B := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hk).mp hj.2
    exact ⟨⟨hA_lt, hB_le⟩, dvd_mul_right k j⟩
  · intro j₁ _ j₂ _ heq
    exact Nat.mul_left_cancel hk heq
  · rintro m hm
    rw [Finset.mem_filter, Finset.mem_Ioc] at hm
    rcases hm with ⟨⟨hAm, hmB⟩, ⟨j, rfl⟩⟩
    refine ⟨j, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩
    · exact (Nat.div_lt_iff_lt_mul hk).mpr (by rw [mul_comm]; exact hAm)
    · exact (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; exact hmB)

/-- **T139.2 (Exact `1D` `biUnion` Prime & `k`-Multiple Counting on Disjoint Cofactor Windows)**:
Across `B₁ = (Finset.Icc d (p_n / H)).filter Nat.Prime`, `V_d = B₁.biUnion (fun q₁ ↦ Ioc (p_n / q₁) (U_n / q₁))`
is pairwise disjoint (`T127.2`), so both prime counts and `k`-divisible counts (`1 ≤ k`) decompose additively. -/
theorem card_primes_and_multiples_biUnion_disjoint_cofactor_windows
    {n d : ℕ} (hd1 : 1 ≤ d) :
    let B₁ := (Finset.Icc d (nthPrime n / andricaSpan n)).filter Nat.Prime
    let V_d := B₁.biUnion (fun q₁ ↦ Finset.Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁))
    ((V_d.filter Nat.Prime).card =
      ∑ q₁ ∈ B₁, ((Finset.Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁)).filter Nat.Prime).card) ∧
    (∀ k : ℕ, 1 ≤ k →
      (V_d.filter (fun m ↦ k ∣ m)).card =
        ∑ q₁ ∈ B₁, (counterexampleUpper n / (k * q₁) - nthPrime n / (k * q₁))) := by
  intro B₁ V_d
  let W : ℕ → Finset ℕ :=
    fun q₁ ↦ Finset.Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁)
  have hdisj : (B₁ : Set ℕ).PairwiseDisjoint W := by
    intro q₁ hq₁ q₂ hq₂ hne
    simp only [Finset.mem_coe, B₁, Finset.mem_filter, Finset.mem_Icc] at hq₁ hq₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact cofactor_windows_pairwise_disjoint_below_div_span (by omega) hlt hq₂.1.2
    · exact (cofactor_windows_pairwise_disjoint_below_div_span (by omega) hlt hq₁.1.2).symm
  have hfilter_biUnion : ∀ (P : ℕ → Prop) [DecidablePred P],
      (V_d.filter P).card = ∑ q₁ ∈ B₁, ((W q₁).filter P).card := by
    intro P _
    have heq : V_d.filter P = B₁.biUnion (fun q₁ ↦ (W q₁).filter P) := by
      ext m
      simp only [V_d, W, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨q₁, hq₁, hm⟩, hP⟩
        exact ⟨q₁, hq₁, hm, hP⟩
      · rintro ⟨q₁, hq₁, hm, hP⟩
        exact ⟨⟨q₁, hq₁, hm⟩, hP⟩
    rw [heq, Finset.card_biUnion]
    intro q₁ hq₁ q₂ hq₂ hne
    exact (hdisj hq₁ hq₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  refine ⟨hfilter_biUnion Nat.Prime, fun k hk ↦ ?_⟩
  rw [hfilter_biUnion (fun m ↦ k ∣ m)]
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  dsimp only [W]
  rw [card_Ioc_filter_dvd_t139 hk, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm q₁ k]

/-- **T139.3 (Endgame Gateway `3U'` — Non-Vacuous `H / log p_n`-Scale Balanced-Semiprime Gateway)**:
Because `OverlappingBalanced` is `O(H / (log p_n)^2) = o(H / log p_n)` (`T137.2`), saving any `ε * H / log p_n`
below `card(I_n^{210})` on `Unbalanced + DisjointBalanced` implies `∀ᶠ n in atTop, AndricaAt n`. -/
theorem exists_log_saving_disjoint_window_balanced_semiprime_gateway
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n in Filter.atTop, 11 ≤ d n ∧ d n ≤ nthPrime n ∧ counterexampleUpper n < (d n) ^ 3)
    (hbound : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in Filter.atTop,
      (((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210 ∧ m.minFac < d n)).card : ℝ) +
      (∑ q₁ ∈ (Finset.Icc (d n) (nthPrime n / andricaSpan n)).filter Nat.Prime,
        (((Finset.Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁)).filter Nat.Prime).card : ℝ)) ≤
      (((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210)).card : ℝ) -
        ε * (andricaSpan n : ℝ) / Real.log (nthPrime n : ℝ)) :
    ∀ᶠ n in Filter.atTop, AndricaAt n := by
  obtain ⟨ε, hε_pos, hev_bound⟩ := hbound
  obtain ⟨C, hC_pos, hcard_overlap⟩ := exists_overlapping_octave_semiprime_card_le_div_log_sq
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hlog_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.log (nthPrime n : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hp_atTop
  have hev_all : ∀ᶠ n : ℕ in Filter.atTop,
      (7 : ℝ) ≤ (nthPrime n : ℝ) ∧
      C / ε + 1 ≤ Real.log (nthPrime n : ℝ) ∧
      (11 ≤ d n ∧ d n ≤ nthPrime n ∧ counterexampleUpper n < (d n) ^ 3) ∧
      ((((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210 ∧ m.minFac < d n)).card : ℝ) +
        (∑ q₁ ∈ (Finset.Icc (d n) (nthPrime n / andricaSpan n)).filter Nat.Prime,
          (((Finset.Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁)).filter Nat.Prime).card : ℝ)) ≤
        (((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210)).card : ℝ) -
          ε * (andricaSpan n : ℝ) / Real.log (nthPrime n : ℝ)) :=
    (hp_atTop.eventually_ge_atTop 7).and
      ((hlog_atTop.eventually_ge_atTop (C / ε + 1)).and (hd.and hev_bound))
  refine hev_all.mono fun n hn ↦ ?_
  rcases hn with ⟨hp_ge7, hlog_ge, ⟨hd11, _, hcube⟩, hbound_n⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  have hp7 : 7 ≤ p := by exact_mod_cast hp_ge7
  have hH_pos_nat : 0 < H := by
    dsimp only [H]
    rw [andricaSpan_eq_one_add_natSqrt]
    omega
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos_nat
  have hlog_pos : 0 < Real.log (p : ℝ) := by
    have hC_nn : 0 ≤ C / ε := div_nonneg hC_pos.le hε_pos.le
    linarith
  by_contra hnot
  have hpart := card_wheel210_counterexampleInterval_eq_unbalanced_add_balanced hnot hd11 hcube
  set P_all := (Finset.Icc (d n) (Nat.sqrt U)).filter Nat.Prime
  set P_disj := (Finset.Icc (d n) (p / H)).filter Nat.Prime
  set P_over := (Finset.Ioc (p / H) (Nat.sqrt U)).filter Nat.Prime
  let A : ℕ → Finset ℕ := fun q₁ ↦ (Finset.Ioc (max (q₁ - 1) (p / q₁)) (U / q₁)).filter Nat.Prime
  have hP_sub : P_all ⊆ P_disj ∪ P_over := by
    intro q₁ hq1
    simp only [P_all, P_disj, P_over, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Ioc] at hq1 ⊢
    rcases le_or_gt q₁ (p / H) with hle | hgt
    · exact Or.inl ⟨⟨hq1.1.1, hle⟩, hq1.2⟩
    · exact Or.inr ⟨⟨hgt, hq1.1.2⟩, hq1.2⟩
  have hP_disj : Disjoint P_disj P_over := by
    rw [Finset.disjoint_left]
    intro q₁ h1 h2
    simp only [P_disj, P_over, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hbal_le :
      (P_all.sigma A).card ≤ (∑ q₁ ∈ P_disj, (A q₁).card) + (P_over.sigma A).card := by
    rw [Finset.card_sigma, Finset.card_sigma, ← Finset.sum_union hP_disj]
    exact Finset.sum_le_sum_of_subset hP_sub
  have hdisj_rewrite :
      (∑ q₁ ∈ P_disj, (A q₁).card) =
        ∑ q₁ ∈ P_disj, ((Finset.Ioc (p / q₁) (U / q₁)).filter Nat.Prime).card := by
    refine Finset.sum_congr rfl fun q₁ hq1 ↦ ?_
    simp only [P_disj, Finset.mem_filter, Finset.mem_Icc] at hq1
    have hq1_ge1 : 1 ≤ q₁ := by omega
    have hmax := max_pred_div_eq_div_of_le_div_span hq1_ge1 hq1.1.2
    dsimp only [A]
    rw [hmax]
  have hpart_real :
      (((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210)).card : ℝ) ≤
        (((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210 ∧ m.minFac < d n)).card : ℝ) +
          (∑ q₁ ∈ P_disj, (((Finset.Ioc (p / q₁) (U / q₁)).filter Nat.Prime).card : ℝ)) +
          ((P_over.sigma A).card : ℝ) := by
    have hnat :
        ((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210)).card ≤
          ((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210 ∧ m.minFac < d n)).card +
            (∑ q₁ ∈ P_disj, ((Finset.Ioc (p / q₁) (U / q₁)).filter Nat.Prime).card) +
            (P_over.sigma A).card := by
      have hbal_le' :
          (P_all.sigma A).card ≤
            (∑ q₁ ∈ P_disj, ((Finset.Ioc (p / q₁) (U / q₁)).filter Nat.Prime).card) +
              (P_over.sigma A).card := by
        rw [← hdisj_rewrite]
        exact hbal_le
      dsimp only [A, P_all, P_disj, P_over, p, U, H] at hpart hbal_le' ⊢
      omega
    exact_mod_cast hnat
  have hover := hcard_overlap n hp7
  have hdiv_le : ε * (H : ℝ) / Real.log (p : ℝ) ≤ C * (H : ℝ) / (Real.log (p : ℝ)) ^ 2 := by
    linarith only [hpart_real, hover, hbound_n]
  have hmul_le : ε * (H : ℝ) * Real.log (p : ℝ) ≤ C * (H : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hdiv_le (sq_pos_of_pos hlog_pos).le
    have h2 : ε * (H : ℝ) / Real.log (p : ℝ) * (Real.log (p : ℝ)) ^ 2 =
        ε * (H : ℝ) * Real.log (p : ℝ) := by
      field_simp [hlog_pos.ne']
    have h3 : C * (H : ℝ) / (Real.log (p : ℝ)) ^ 2 * (Real.log (p : ℝ)) ^ 2 = C * (H : ℝ) := by
      field_simp [hlog_pos.ne']
    linarith
  have hC_lt : C * (H : ℝ) < ε * (H : ℝ) * Real.log (p : ℝ) := by
    have hC_lt_eps_log : C < ε * Real.log (p : ℝ) := by
      have h1 : C / ε < Real.log (p : ℝ) := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 hε_pos
      have h3 : ε * (C / ε) = C := by field_simp [hε_pos.ne']
      linarith
    have h4 := mul_lt_mul_of_pos_right hC_lt_eps_log hH_pos
    linarith [show ε * Real.log (p : ℝ) * (H : ℝ) = ε * (H : ℝ) * Real.log (p : ℝ) by ring]
  linarith

end Andrica
