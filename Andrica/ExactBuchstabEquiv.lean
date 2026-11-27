import Andrica.Counterexample
import Andrica.HyperbolicBinomialEquiv
import Mathlib.NumberTheory.PrimeCounting

/-!
# Task `T49` — Exact Depth-1 Buchstab Smooth + Cofactor Partition & All-`n` `↔` Equivalence (`Gateway 3F`)

Isolated Neon proof task (`Andrica/Tasks/T49_ExactBuchstabEquiv.lean`).
Read `research/mathlib_kb/15_wave12_modular_ap_buchstab.md`, `Andrica/Counterexample.lean`,
and `Andrica/HyperbolicBinomialEquiv.lean` first!

Establishes for **every `n : ℕ`** (`n = 0, 1, 2, ...`, zero cutoff):
1. `counterexampleUpper_lt_sqrt_add_two_sq`: `counterexampleUpper n < (Nat.sqrt (nthPrime n) + 2) ^ 2`.
2. `existsUnique_large_prime_dvd_of_not_smooth`: Every `m ∈ counterexampleInterval n \ andricaSmoothSet n`
   has a **unique** prime divisor `q > Nat.sqrt (nthPrime n) + 1`, with cofactor `m / q ≤ Nat.sqrt (nthPrime n) + 1`
   (and `m / q = 1 ↔ m.Prime`).
3. `primeCounting_jump_add_smooth_add_cofactor_eq_andricaSpan`: Exact depth-1 Buchstab cardinality identity
   `(π(U_n) - π(p_n)) + |andricaSmoothSet n| + ∑_{d=2}^{⌊√p_n⌋ + 1} (π(U_n / d) - π(max(⌊√p_n⌋ + 1, p_n / d))) = andricaSpan n`.
4. `andricaAt_iff_smooth_add_cofactor_lt_andricaSpan` (**Endgame Gateway 3F**):
   `AndricaAt n ↔ |andricaSmoothSet n| + ∑_{d=2}^{⌊√p_n⌋ + 1} (π(U_n / d) - π(max(⌊√p_n⌋ + 1, p_n / d))) < andricaSpan n`!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Classical

/-- The subset of `(Nat.sqrt (nthPrime n) + 1)`-smooth integers inside `counterexampleInterval n`. -/
noncomputable def andricaSmoothSet (n : ℕ) : Finset ℕ :=
  (counterexampleInterval n).filter
    (fun m ↦ ∀ q : ℕ, q.Prime → q ∣ m → q ≤ Nat.sqrt (nthPrime n) + 1)

/-- **T49.1**: For every `n : ℕ`, `counterexampleUpper n < (Nat.sqrt (nthPrime n) + 2) ^ 2`, preventing
any integer in `counterexampleInterval n` from having two prime factors `> Nat.sqrt (nthPrime n) + 1`. -/
theorem counterexampleUpper_lt_sqrt_add_two_sq (n : ℕ) :
    counterexampleUpper n < (Nat.sqrt (nthPrime n) + 2) ^ 2 := by
  set p := nthPrime n
  set s := Nat.sqrt p
  have hU : counterexampleUpper n = p + andricaSpan n := by
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hH : andricaSpan n = 1 + Nat.sqrt (4 * p) := andricaSpan_eq_one_add_natSqrt n
  have hp_lt : p < (s + 1) ^ 2 := Nat.lt_succ_sqrt' p
  have h4p_lt : 4 * p < (2 * s + 2) ^ 2 := by nlinarith
  have hsqrt4p_lt : Nat.sqrt (4 * p) < 2 * s + 2 := Nat.sqrt_lt'.mpr h4p_lt
  nlinarith

/-- **T49.2**: Every integer `m ∈ counterexampleInterval n` that is not `(Nat.sqrt (nthPrime n) + 1)`-smooth
has a **unique** prime divisor `q > Nat.sqrt (nthPrime n) + 1`. -/
theorem existsUnique_large_prime_dvd_of_not_smooth {n m : ℕ}
    (hm : m ∈ counterexampleInterval n) (hns : m ∉ andricaSmoothSet n) :
    ∃! q : ℕ, q.Prime ∧ Nat.sqrt (nthPrime n) + 1 < q ∧ q ∣ m := by
  set s := Nat.sqrt (nthPrime n)
  simp only [andricaSmoothSet, Finset.mem_filter, hm, true_and] at hns
  push Not at hns
  obtain ⟨q, hq, hqm, hsq⟩ := hns
  refine ⟨q, ⟨hq, hsq, hqm⟩, ?_⟩
  rintro q' ⟨hq', hsq', hq'm⟩
  by_contra hne
  have hcop : Nat.Coprime q' q := (Nat.coprime_primes hq' hq).mpr hne
  have hdvd : q' * q ∣ m := hcop.mul_dvd_of_dvd_of_dvd hq'm hqm
  rw [counterexampleInterval, Finset.mem_Ioc] at hm
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hm.1
  have hmul_le : q' * q ≤ m := Nat.le_of_dvd hm_pos hdvd
  have hU_lt : counterexampleUpper n < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
  nlinarith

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

/-- **T49.3 (Exact Depth-1 Buchstab Smooth + Semiprime Cofactor Partition)**:
For every `n : ℕ`, `counterexampleInterval n` of length `andricaSpan n` partitions disjointly into:
- primes in `(nthPrime n, counterexampleUpper n]`,
- `(Nat.sqrt (nthPrime n) + 1)`-smooth integers (`andricaSmoothSet n`), and
- products `d * q` with `2 ≤ d ≤ Nat.sqrt (nthPrime n) + 1` and prime `q > max (Nat.sqrt (nthPrime n) + 1) (nthPrime n / d)`. -/
theorem primeCounting_jump_add_smooth_add_cofactor_eq_andricaSpan (n : ℕ) :
    (Nat.primeCounting (counterexampleUpper n) - Nat.primeCounting (nthPrime n)) +
      (andricaSmoothSet n).card +
      (∑ d ∈ Finset.Icc 2 (Nat.sqrt (nthPrime n) + 1),
        (Nat.primeCounting (counterexampleUpper n / d) -
          Nat.primeCounting (max (Nat.sqrt (nthPrime n) + 1) (nthPrime n / d)))) =
      andricaSpan n := by
  set p := nthPrime n
  set s := Nat.sqrt p
  set U := counterexampleUpper n
  set I := counterexampleInterval n
  set nonSmooth := I \ andricaSmoothSet n
  have hI_card : I.card = andricaSpan n := by
    rw [show I = counterexampleInterval n from rfl, card_counterexampleInterval]
    unfold andricaSpan
    omega
  have hsmooth_sub : andricaSmoothSet n ⊆ I := by
    unfold andricaSmoothSet
    exact Finset.filter_subset _ _
  have hsplit1 : nonSmooth.card + (andricaSmoothSet n).card = I.card :=
    Finset.card_sdiff_add_card_eq_card hsmooth_sub
  have hsplit2 : (nonSmooth.filter Nat.Prime).card + (nonSmooth.filter (fun m ↦ ¬ m.Prime)).card =
      nonSmooth.card :=
    Finset.card_filter_add_card_filter_not _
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
  have hprimes_card : (nonSmooth.filter Nat.Prime).card =
      Nat.primeCounting U - Nat.primeCounting p := by
    rw [hprimes_eq, card_filter_prime_Ioc]
  set S : Finset (Σ _d : ℕ, ℕ) :=
    (Finset.Icc 2 (s + 1)).sigma
      (fun d ↦ (Finset.Ioc (max (s + 1) (p / d)) (U / d)).filter Nat.Prime)
  have hS_card : S.card =
      ∑ d ∈ Finset.Icc 2 (s + 1),
        (Nat.primeCounting (U / d) - Nat.primeCounting (max (s + 1) (p / d))) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    exact card_filter_prime_Ioc _ _
  have hbij : S.card = (nonSmooth.filter (fun m ↦ ¬ m.Prime)).card := by
    refine Finset.card_bij
      (fun x _ ↦ x.1 * x.2)
      (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
      (fun m hm ↦ ?_)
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
  omega

/-- **T49.4 (Endgame Gateway 3F — Exact All-`n` Smooth + Cofactor Count `↔` Criterion)**:
For every `n : ℕ`, `AndricaAt n` holds if and only if the `(⌊√p_n⌋ + 1)`-smooth count plus the
semiprime cofactor prime count is strictly less than `andricaSpan n`. -/
theorem andricaAt_iff_smooth_add_cofactor_lt_andricaSpan (n : ℕ) :
    AndricaAt n ↔
      (andricaSmoothSet n).card +
        (∑ d ∈ Finset.Icc 2 (Nat.sqrt (nthPrime n) + 1),
          (Nat.primeCounting (counterexampleUpper n / d) -
            Nat.primeCounting (max (Nat.sqrt (nthPrime n) + 1) (nthPrime n / d)))) <
        andricaSpan n := by
  have hpart := primeCounting_jump_add_smooth_add_cofactor_eq_andricaSpan n
  have hand :
      AndricaAt n ↔
        0 < Nat.primeCounting (counterexampleUpper n) - Nat.primeCounting (nthPrime n) := by
    rw [← card_filter_prime_Ioc, Finset.card_pos, andricaAt_iff_exists_prime_lt_sq]
    constructor
    · rintro ⟨q, hq, hgt, hlt_sq⟩
      refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, ?_⟩, hq⟩⟩
      exact Nat.le_floor hlt_sq.le
    · rintro ⟨q, hq⟩
      rw [Finset.mem_filter, Finset.mem_Ioc] at hq
      have hle : (q : ℝ) ≤ (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 :=
        (Nat.le_floor_iff (by positivity)).mp hq.1.2
      have hne : (q : ℝ) ≠ (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 :=
        natCast_ne_sqrt_prime_add_one_sq (nthPrime_prime n) q
      exact ⟨q, hq.2, hq.1.1, hle.lt_of_ne hne⟩
  rw [hand]
  omega

end Andrica
