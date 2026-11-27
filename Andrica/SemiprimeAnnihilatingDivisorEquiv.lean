import Andrica.ExactBuchstabEquiv
import Andrica.SymmetricDivisorSumIdentity

/-!
# Task `T82` — Exact Semiprime-Annihilating `(4 - τ)` Buchstab–Divisor Identity & Gateway 3O

Isolated Neon proof task (`Andrica/Tasks/T82_SemiprimeAnnihilatingDivisorEquiv.lean`).
Read `Andrica/ExactBuchstabEquiv.lean` (`primeCounting_jump_add_smooth_add_cofactor_eq_andricaSpan`,
`andricaAt_iff_smooth_add_cofactor_lt_andricaSpan`), `Andrica/UpperOctaveCollisionIdentity.lean`
(`moebius_sum_counterexampleInterval_eq` for the exact `Finset.sigma` cofactor bijection pattern), and
`Andrica/SymmetricDivisorSumIdentity.lean` (`sum_card_divisors_counterexampleInterval_eq`) first!

Combines the exact symmetric hyperbola divisor sum `∑_{m ∈ I_n} τ(m)` (`T79.2`) with the exact depth-1
Buchstab partition (`T49.3`) to obtain an all-`n ≥ 1` (`0`-violation) **semiprime-annihilating** identity
(**Endgame Gateway 3O**):
- Every prime `q ∈ I_n` has `4 - τ(q) = +2`!
- Every prime-`d` semiprime cofactor `p_1 * q ∈ I_n \ Smooth` (`p_1 ≤ s + 1 < q`) has `τ(p_1) = 2` and
  `τ(p_1 * q) = 4`, so its `(τ(d) - 2)` weight **vanishes identically (`0`)**!
- Only `andricaSmoothSet n` (`τ(m) - 4`) and **composite** `d ≤ s + 1` cofactors (`2 * (τ(d) - 2) ≥ 2`)
  remain!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma card_filter_prime_Ioc (a b : ℕ) :
    ((Finset.Ioc a b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting a := by
  rcases le_or_gt a b with hab | hba
  · have hsub : Nat.primesLE a ⊆ Nat.primesLE b := Nat.primesLE_mono hab
    have hsdiff : Nat.primesLE b \ Nat.primesLE a = (Finset.Ioc a b).filter Nat.Prime := by
      ext m
      simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hmb, hmp⟩, hna⟩
        exact ⟨⟨lt_of_not_ge fun hma ↦ hna ⟨hma, hmp⟩, hmb⟩, hmp⟩
      · rintro ⟨⟨hma, hmb⟩, hmp⟩
        exact ⟨⟨hmb, hmp⟩, fun h ↦ absurd h.1 (not_le_of_gt hma)⟩
    rw [← hsdiff, Finset.card_sdiff_of_subset hsub,
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  · have hemp : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty_of_le hba.le
    have hle : Nat.primeCounting b ≤ Nat.primeCounting a := Nat.monotone_primeCounting hba.le
    rw [hemp, Finset.filter_empty, Finset.card_empty, Nat.sub_eq_zero_of_le hle]

private lemma sqrt_succ_le_nthPrime (n : ℕ) :
    Nat.sqrt (nthPrime n) + 1 ≤ nthPrime n := by
  set p := nthPrime n
  set s := Nat.sqrt p
  have hp2 : 2 ≤ p := two_le_nthPrime n
  rcases le_or_gt s 1 with hs1 | hs2
  · omega
  · have hsq : s ^ 2 ≤ p := Nat.sqrt_le' p
    nlinarith

/-- **T82.1 (Exact Semiprime-Annihilating `(4 - τ)` Buchstab–Divisor Identity)**:
For every `n ≥ 1`, `2 * Δπ(I_n)` equals `2 * H - 2 * ∑_{d=2}^{s+1} (U_n/d - p_n/d) + {1, 3}` plus
`∑_{m ∈ Smooth} (τ(m) - 4)` plus `2 * ∑_{d=2}^{s+1} (τ(d) - 2) * Δπ(J_d)` (where every prime `d` has
`τ(d) - 2 = 0`, annihilating 100% of prime-`d` semiprime cofactors!). -/
theorem two_mul_primeCounting_jump_eq_four_sub_divisors {n : ℕ} (hn : 1 ≤ n) :
    2 * ((Nat.primeCounting (counterexampleUpper n) - Nat.primeCounting (nthPrime n) : ℕ) : ℤ) =
      2 * (andricaSpan n : ℤ) -
        2 * (∑ d ∈ Finset.Icc 2 (Nat.sqrt (nthPrime n) + 1),
          ((counterexampleUpper n / d - nthPrime n / d : ℕ) : ℤ)) +
        (if nthPrime n < Nat.sqrt (nthPrime n) * (Nat.sqrt (nthPrime n) + 1) then (3 : ℤ) else 1) +
        (∑ m ∈ andricaSmoothSet n, ((m.divisors.card : ℤ) - 4)) +
        2 * (∑ d ∈ Finset.Icc 2 (Nat.sqrt (nthPrime n) + 1),
          ((d.divisors.card : ℤ) - 2) *
            ((Nat.primeCounting (counterexampleUpper n / d) -
              Nat.primeCounting (max (Nat.sqrt (nthPrime n) + 1) (nthPrime n / d)) : ℕ) : ℤ)) := by
  classical
  set p := nthPrime n
  set s := Nat.sqrt p
  set U := counterexampleUpper n
  set I := counterexampleInterval n
  set H := andricaSpan n
  let corr : ℕ := if p < s * (s + 1) then 3 else 1
  have hI_card : I.card = H := by
    rw [show I = counterexampleInterval n from rfl, card_counterexampleInterval]
    unfold H andricaSpan
    omega
  have hU_eq : U = p + H := by
    rw [show U = counterexampleUpper n from rfl, counterexampleUpper_eq]
    unfold H andricaSpan
    omega
  have hH_ge3 : 3 ≤ H := by
    have hp2 : 2 ≤ p := two_le_nthPrime n
    have hH_nat : H = 1 + Nat.sqrt (4 * p) := andricaSpan_eq_one_add_natSqrt n
    have hsqrt_ge2 : 2 ≤ Nat.sqrt (4 * p) := Nat.le_sqrt.mpr (by omega)
    omega
  have hwayA :
      (∑ m ∈ I, ((4 : ℤ) - (m.divisors.card : ℤ))) =
        2 * (H : ℤ) -
          2 * (∑ d ∈ Finset.Icc 2 (s + 1), ((U / d - p / d : ℕ) : ℤ)) +
          (if p < s * (s + 1) then (3 : ℤ) else 1) := by
    have hsum_A1 :
        (∑ m ∈ I, ((4 : ℤ) - (m.divisors.card : ℤ))) =
          4 * (H : ℤ) - ((∑ m ∈ I, m.divisors.card : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hI_card]
      push_cast
      ring
    have hdiv_nat :
        (∑ m ∈ I, m.divisors.card) =
          2 * (∑ d ∈ Finset.Icc 1 (s + 1), (U / d - p / d)) - corr :=
      sum_card_divisors_counterexampleInterval_eq hn
    have hIcc_split :
        (∑ d ∈ Finset.Icc 1 (s + 1), (U / d - p / d)) =
          H + ∑ d ∈ Finset.Icc 2 (s + 1), (U / d - p / d) := by
      have h1 : Finset.Icc 1 (s + 1) = insert 1 (Finset.Icc 2 (s + 1)) := by
        ext d
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnot : 1 ∉ Finset.Icc 2 (s + 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [h1, Finset.sum_insert hnot, Nat.div_one, Nat.div_one, hU_eq]
      omega
    have hcorr_le : corr ≤ 2 * (∑ d ∈ Finset.Icc 1 (s + 1), (U / d - p / d)) := by
      have hcorr_le3 : corr ≤ 3 := by
        dsimp [corr]
        split_ifs <;> omega
      omega
    have hdiv_int :
        ((∑ m ∈ I, m.divisors.card : ℕ) : ℤ) =
          2 * ((H : ℤ) + ∑ d ∈ Finset.Icc 2 (s + 1), ((U / d - p / d : ℕ) : ℤ)) -
            (if p < s * (s + 1) then (3 : ℤ) else 1) := by
      rw [hdiv_nat, Nat.cast_sub hcorr_le, hIcc_split]
      push_cast
      dsimp [corr]
      split_ifs <;> ring
    rw [hsum_A1, hdiv_int]
    ring
  set nonSmooth := I \ andricaSmoothSet n
  have hsmooth_sub : andricaSmoothSet n ⊆ I := Finset.filter_subset _ _
  have hsplit1 :
      (∑ m ∈ I, ((4 : ℤ) - (m.divisors.card : ℤ))) =
        (∑ m ∈ nonSmooth, ((4 : ℤ) - (m.divisors.card : ℤ))) +
          ∑ m ∈ andricaSmoothSet n, ((4 : ℤ) - (m.divisors.card : ℤ)) := by
    rw [← Finset.sum_sdiff hsmooth_sub]
  have hsplit2 :
      (∑ m ∈ nonSmooth, ((4 : ℤ) - (m.divisors.card : ℤ))) =
        (∑ m ∈ nonSmooth.filter Nat.Prime, ((4 : ℤ) - (m.divisors.card : ℤ))) +
          ∑ m ∈ nonSmooth.filter (fun m ↦ ¬ m.Prime), ((4 : ℤ) - (m.divisors.card : ℤ)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hprimes_eq : nonSmooth.filter Nat.Prime = (Finset.Ioc p U).filter Nat.Prime := by
    ext m
    simp only [nonSmooth, I, counterexampleInterval, Finset.mem_filter, Finset.mem_sdiff,
      andricaSmoothSet, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hmI, _⟩, hmP⟩
      exact ⟨hmI, hmP⟩
    · rintro ⟨hmI, hmP⟩
      refine ⟨⟨hmI, ?_⟩, hmP⟩
      intro hmem
      have hs_le : s + 1 ≤ p := sqrt_succ_le_nthPrime n
      have hm_le : m ≤ s + 1 := hmem.2 m hmP dvd_rfl
      omega
  have hprimes_sum :
      (∑ m ∈ nonSmooth.filter Nat.Prime, ((4 : ℤ) - (m.divisors.card : ℤ))) =
        2 * ((Nat.primeCounting U - Nat.primeCounting p : ℕ) : ℤ) := by
    have hterm : ∀ m ∈ nonSmooth.filter Nat.Prime,
        ((4 : ℤ) - (m.divisors.card : ℤ)) = 2 := by
      intro m hm
      have hmP : m.Prime := (Finset.mem_filter.mp hm).2
      have hcard : m.divisors.card = 2 := by
        rw [hmP.divisors, Finset.card_pair hmP.ne_one.symm]
      rw [hcard]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      hprimes_eq, card_filter_prime_Ioc]
    ring
  have hsmooth_sum :
      (∑ m ∈ andricaSmoothSet n, ((4 : ℤ) - (m.divisors.card : ℤ))) =
        - ∑ m ∈ andricaSmoothSet n, ((m.divisors.card : ℤ) - 4) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  set S : Finset (Σ _d : ℕ, ℕ) :=
    (Finset.Icc 2 (s + 1)).sigma
      (fun d ↦ (Finset.Ioc (max (s + 1) (p / d)) (U / d)).filter Nat.Prime)
  have hbij_sum :
      (∑ x ∈ S, ((4 : ℤ) - ((x.1 * x.2).divisors.card : ℤ))) =
        ∑ m ∈ nonSmooth.filter (fun m ↦ ¬ m.Prime), ((4 : ℤ) - (m.divisors.card : ℤ)) := by
    refine Finset.sum_bij
      (fun x _ ↦ x.1 * x.2)
      (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
      (fun m hm ↦ ?_)
      (fun _ _ ↦ rfl)
    · simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc] at hx
      rcases hx with ⟨⟨hd2, _⟩, ⟨hmax, hqU⟩, hqP⟩
      have hd_pos : 0 < x.1 := by omega
      have hsq : s + 1 < x.2 := lt_of_le_of_lt (le_max_left _ _) hmax
      have hpd : p / x.1 < x.2 := lt_of_le_of_lt (le_max_right _ _) hmax
      have hpm : p < x.1 * x.2 := by
        rw [mul_comm]
        exact (Nat.div_lt_iff_lt_mul hd_pos).mp hpd
      have hmU : x.1 * x.2 ≤ U := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hd_pos).mp hqU
      have hmI : x.1 * x.2 ∈ I := Finset.mem_Ioc.mpr ⟨hpm, hmU⟩
      have hns : x.1 * x.2 ∉ andricaSmoothSet n := by
        intro hmem
        rw [andricaSmoothSet, Finset.mem_filter] at hmem
        have hle : x.2 ≤ s + 1 := hmem.2 x.2 hqP (dvd_mul_left x.2 x.1)
        omega
      have hnp : ¬ (x.1 * x.2).Prime := Nat.not_prime_mul (by omega) (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hmI, hns⟩, hnp⟩
    · simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc] at hx₁ hx₂
      rcases hx₁ with ⟨⟨hd₁, _⟩, ⟨hmax₁, hqU₁⟩, hqP₁⟩
      rcases hx₂ with ⟨⟨hd₂, _⟩, ⟨hmax₂, hqU₂⟩, hqP₂⟩
      have hd₁_pos : 0 < x₁.1 := by omega
      have hpd₁ : p / x₁.1 < x₁.2 := lt_of_le_of_lt (le_max_right _ _) hmax₁
      have hpm₁ : p < x₁.1 * x₁.2 := by
        rw [mul_comm]
        exact (Nat.div_lt_iff_lt_mul hd₁_pos).mp hpd₁
      have hmU₁ : x₁.1 * x₁.2 ≤ U := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hd₁_pos).mp hqU₁
      have hmI₁ : x₁.1 * x₁.2 ∈ I := Finset.mem_Ioc.mpr ⟨hpm₁, hmU₁⟩
      have hns₁ : x₁.1 * x₁.2 ∉ andricaSmoothSet n := by
        intro hmem
        rw [andricaSmoothSet, Finset.mem_filter] at hmem
        have hle : x₁.2 ≤ s + 1 := hmem.2 x₁.2 hqP₁ (dvd_mul_left x₁.2 x₁.1)
        have : s + 1 < x₁.2 := lt_of_le_of_lt (le_max_left _ _) hmax₁
        omega
      obtain ⟨q, _, huniq⟩ := existsUnique_large_prime_dvd_of_not_smooth hmI₁ hns₁
      have hq₁ : x₁.2 = q := huniq x₁.2 ⟨hqP₁, lt_of_le_of_lt (le_max_left _ _) hmax₁, dvd_mul_left _ _⟩
      have hq₂ : x₂.2 = q := by
        refine huniq x₂.2 ⟨hqP₂, lt_of_le_of_lt (le_max_left _ _) hmax₂, ?_⟩
        rw [heq]
        exact dvd_mul_left _ _
      have h2eq : x₁.2 = x₂.2 := hq₁.trans hq₂.symm
      have h1eq : x₁.1 = x₂.1 := by
        have hq_pos : 0 < x₁.2 := hqP₁.pos
        rw [h2eq] at heq
        exact Nat.mul_right_cancel (h2eq ▸ hq_pos) heq
      exact Sigma.ext h1eq (heq_of_eq h2eq)
    · simp only [nonSmooth, Finset.mem_filter, Finset.mem_sdiff] at hm
      rcases hm with ⟨⟨hmI, hns⟩, hm_np⟩
      obtain ⟨q, ⟨hqP, hsq, hqm⟩, _⟩ := existsUnique_large_prime_dvd_of_not_smooth hmI hns
      set d := m / q
      refine ⟨⟨d, q⟩, ?_, Nat.div_mul_cancel hqm⟩
      have hmI' := Finset.mem_Ioc.mp hmI
      have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hmI'.1
      have hmul : d * q = m := Nat.div_mul_cancel hqm
      have hd_ne_zero : d ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hmul
        omega
      have hd_ne_one : d ≠ 1 := by
        intro h1
        rw [h1, one_mul] at hmul
        exact hm_np (hmul ▸ hqP)
      have hd_ge2 : 2 ≤ d := by
        rcases hd_eq : d with _ | _ | k
        · exact absurd hd_eq hd_ne_zero
        · exact absurd hd_eq hd_ne_one
        · exact Nat.le_add_left 2 k
      have hU_lt : U < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
      have hd_le : d ≤ s + 1 := by nlinarith
      have hd_pos : 0 < d := by omega
      have hpd : p / d < q := by
        refine (Nat.div_lt_iff_lt_mul hd_pos).mpr ?_
        rw [mul_comm, hmul]
        exact hmI'.1
      have hqU : q ≤ U / d := by
        refine (Nat.le_div_iff_mul_le hd_pos).mpr ?_
        rw [mul_comm, hmul]
        exact hmI'.2
      simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hd_ge2, hd_le⟩, ⟨max_lt hsq hpd, hqU⟩, hqP⟩
  have hS_sum :
      (∑ x ∈ S, ((4 : ℤ) - ((x.1 * x.2).divisors.card : ℤ))) =
        -(2 * (∑ d ∈ Finset.Icc 2 (s + 1),
          ((d.divisors.card : ℤ) - 2) *
            ((Nat.primeCounting (U / d) - Nat.primeCounting (max (s + 1) (p / d)) : ℕ) : ℤ))) := by
    have hterm : ∀ x ∈ S,
        ((4 : ℤ) - ((x.1 * x.2).divisors.card : ℤ)) =
          -(2 * ((x.1.divisors.card : ℤ) - 2)) := by
      intro x hx
      simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc] at hx
      rcases hx with ⟨⟨hd2, hd_le⟩, ⟨hmax, _⟩, hqP⟩
      have hsq : s + 1 < x.2 := lt_of_le_of_lt (le_max_left _ _) hmax
      have hndvd : ¬ x.2 ∣ x.1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      have hcop : Nat.Coprime x.1 x.2 := (hqP.coprime_iff_not_dvd.mpr hndvd).symm
      have hmul_div : (x.1 * x.2).divisors.card = x.1.divisors.card * x.2.divisors.card :=
        Nat.Coprime.card_divisors_mul hcop
      have hq_div : x.2.divisors.card = 2 := by
        rw [hqP.divisors, Finset.card_pair hqP.ne_one.symm]
      rw [hmul_div, hq_div]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sigma]
    have hinner : ∀ d ∈ Finset.Icc 2 (s + 1),
        (∑ _q ∈ (Finset.Ioc (max (s + 1) (p / d)) (U / d)).filter Nat.Prime,
          -(2 * ((d.divisors.card : ℤ) - 2))) =
          -(2 * (((d.divisors.card : ℤ) - 2) *
            ((Nat.primeCounting (U / d) - Nat.primeCounting (max (s + 1) (p / d)) : ℕ) : ℤ))) := by
      intro d _
      rw [Finset.sum_const, nsmul_eq_mul, card_filter_prime_Ioc]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hwayB :
      (∑ m ∈ I, ((4 : ℤ) - (m.divisors.card : ℤ))) =
        2 * ((Nat.primeCounting U - Nat.primeCounting p : ℕ) : ℤ) -
          (∑ m ∈ andricaSmoothSet n, ((m.divisors.card : ℤ) - 4)) -
          2 * (∑ d ∈ Finset.Icc 2 (s + 1),
            ((d.divisors.card : ℤ) - 2) *
              ((Nat.primeCounting (U / d) - Nat.primeCounting (max (s + 1) (p / d)) : ℕ) : ℤ)) := by
    rw [hsplit1, hsplit2, hprimes_sum, hsmooth_sum, ← hbij_sum, hS_sum]
    ring
  linarith

/-- **T82.2 (Endgame Gateway 3O — Exact Semiprime-Free Divisor-Excess `↔` Criterion for `AndricaAt n`)**:
For every `n ≥ 1`, `AndricaAt n` holds if and only if the smooth `(τ(m) - 4)` excess plus composite-`d`
cofactor excess plus `{1, 3}` strictly exceeds `2 * (∑_{d=2}^{s+1} (U_n/d - p_n/d) - H)`. -/
theorem andricaAt_iff_divisor_excess_gt {n : ℕ} (hn : 1 ≤ n) :
    AndricaAt n ↔
      2 * (∑ d ∈ Finset.Icc 2 (Nat.sqrt (nthPrime n) + 1),
            ((counterexampleUpper n / d - nthPrime n / d : ℕ) : ℤ)) -
          2 * (andricaSpan n : ℤ) <
        (if nthPrime n < Nat.sqrt (nthPrime n) * (Nat.sqrt (nthPrime n) + 1) then (3 : ℤ) else 1) +
          (∑ m ∈ andricaSmoothSet n, ((m.divisors.card : ℤ) - 4)) +
          2 * (∑ d ∈ Finset.Icc 2 (Nat.sqrt (nthPrime n) + 1),
            ((d.divisors.card : ℤ) - 2) *
              ((Nat.primeCounting (counterexampleUpper n / d) -
                Nat.primeCounting (max (Nat.sqrt (nthPrime n) + 1) (nthPrime n / d)) : ℕ) : ℤ)) := by
  have hpart := primeCounting_jump_add_smooth_add_cofactor_eq_andricaSpan n
  have hand :
      AndricaAt n ↔
        0 < Nat.primeCounting (counterexampleUpper n) - Nat.primeCounting (nthPrime n) := by
    rw [andricaAt_iff_smooth_add_cofactor_lt_andricaSpan n]
    omega
  rw [hand]
  have hid := two_mul_primeCounting_jump_eq_four_sub_divisors hn
  omega

end Andrica
