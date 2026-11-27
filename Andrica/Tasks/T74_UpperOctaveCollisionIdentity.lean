import Andrica.UpperOctaveMultiplicity
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Task `T74` — Exact Upper-Octave Multi-Divisor Collision Identity & All-`n` Möbius–Buchstab Decomposition

Isolated Neon proof task (`Andrica/Tasks/T74_UpperOctaveCollisionIdentity.lean`).
Read `Andrica/ExactBuchstabEquiv.lean` (`T49`) and `Andrica/UpperOctaveMultiplicity.lean` (`T71.3`) first!

Establishes two exact all-`n` (`n = 0, 1, 2, ...`, zero cutoff!) combinatorial identities:
1. `upper_octave_smooth_add_cofactor_add_collisions_eq`: Upgrades `upper_octave_smooth_add_cofactor_le`
   (`T71.3`) from `≤` to **exact `=`** by accounting for the multi-divisor smooth collision sum
   `∑ m ∈ S_high, ((B.filter (fun d ↦ d ∣ m)).card - 1)`!
2. `moebius_sum_counterexampleInterval_eq`: Exact all-`n` Möbius–Buchstab decomposition of
   `∑ m ∈ counterexampleInterval n, ArithmeticFunction.moebius m` into `-Δπ(I_n)` (`μ(q) = -1` on primes),
   `-∑_{d=2}^{s+1} μ(d) Δπ(J_d)` (`μ(d * q) = -μ(d)` since `q > s + 1 ≥ d` is prime and coprime to `d`),
   plus `∑_{m ∈ andricaSmoothSet n} μ(m)`!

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

/-- **T74.1 (Exact All-`n` Upper-Octave Smooth + Cofactor + Multi-Divisor Collision Identity)**:
For every `n : ℕ`, the upper-octave divisor-multiplicity sum `∑ d ∈ B, (U_n / d - p_n / d)` equals
`S_high.card` plus the upper-octave cofactor prime sum plus the exact smooth collision excess
`∑ m ∈ S_high, ((B.filter (fun d ↦ d ∣ m)).card - 1)`. -/
theorem upper_octave_smooth_add_cofactor_add_collisions_eq (n : ℕ) :
    let s := Nat.sqrt (nthPrime n)
    let B := Finset.Ioc ((s + 1) / 2) (s + 1)
    let S_high := (andricaSmoothSet n).filter (fun m ↦ (s + 1) / 2 < maxSmoothDiv n m)
    S_high.card +
      (∑ d ∈ B, (Nat.primeCounting (counterexampleUpper n / d) -
        Nat.primeCounting (max (s + 1) (nthPrime n / d)))) +
      (∑ m ∈ S_high, ((B.filter (fun d ↦ d ∣ m)).card - 1)) =
    ∑ d ∈ B, (counterexampleUpper n / d - nthPrime n / d) := by
  classical
  dsimp only
  set p := nthPrime n
  set s := Nat.sqrt p
  set U := counterexampleUpper n
  set I := counterexampleInterval n
  set B : Finset ℕ := Finset.Ioc ((s + 1) / 2) (s + 1)
  set S_high : Finset ℕ := (andricaSmoothSet n).filter (fun m ↦ (s + 1) / 2 < maxSmoothDiv n m)
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hhalf : 1 ≤ (s + 1) / 2 := Nat.div_pos (by omega) (by omega)
  have hdiv_card : ∀ d ∈ B, U / d - p / d = (I.filter (fun m ↦ d ∣ m)).card := by
    intro d hd
    have hd_pos : 0 < d := by
      rw [Finset.mem_Ioc] at hd
      omega
    rw [← Nat.card_Ioc (p / d) (U / d)]
    refine Finset.card_bij (fun k _ ↦ d * k) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ioc] at hk
      have hpm : p < d * k := by
        rw [mul_comm]
        exact (Nat.div_lt_iff_lt_mul hd_pos).mp hk.1
      have hmU : d * k ≤ U := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hd_pos).mp hk.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpm, hmU⟩, dvd_mul_right d k⟩
    · intro k₁ _ k₂ _ heq
      exact Nat.mul_left_cancel hd_pos heq
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hdvd⟩
      have hmI' : p < m ∧ m ≤ U := by
        simpa [I, counterexampleInterval, Finset.mem_Ioc] using hmI
      refine ⟨m / d, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hdvd⟩
      · refine (Nat.div_lt_iff_lt_mul hd_pos).mpr ?_
        rw [mul_comm, Nat.mul_div_cancel' hdvd]
        exact hmI'.1
      · refine (Nat.le_div_iff_mul_le hd_pos).mpr ?_
        rw [mul_comm, Nat.mul_div_cancel' hdvd]
        exact hmI'.2
  have hsum_eq : ∑ d ∈ B, (U / d - p / d) = ∑ m ∈ I, (B.filter (fun d ↦ d ∣ m)).card := by
    calc ∑ d ∈ B, (U / d - p / d)
        = ∑ d ∈ B, (I.filter (fun m ↦ d ∣ m)).card := Finset.sum_congr rfl hdiv_card
      _ = ∑ d ∈ B, ∑ m ∈ I, (if d ∣ m then 1 else 0) :=
          Finset.sum_congr rfl fun d _ ↦ Finset.card_filter _ _
      _ = ∑ m ∈ I, ∑ d ∈ B, (if d ∣ m then 1 else 0) := Finset.sum_comm
      _ = ∑ m ∈ I, (B.filter (fun d ↦ d ∣ m)).card :=
          Finset.sum_congr rfl fun m _ ↦ (Finset.card_filter _ _).symm
  have hsmooth_sub : andricaSmoothSet n ⊆ I := Finset.filter_subset _ _
  have hsplit_I : ∑ m ∈ I, (B.filter (fun d ↦ d ∣ m)).card =
      (∑ m ∈ andricaSmoothSet n, (B.filter (fun d ↦ d ∣ m)).card) +
        ∑ m ∈ I \ andricaSmoothSet n, (B.filter (fun d ↦ d ∣ m)).card := by
    rw [← Finset.sum_sdiff hsmooth_sub, add_comm]
  have hsplit_smooth : ∑ m ∈ andricaSmoothSet n, (B.filter (fun d ↦ d ∣ m)).card =
      (∑ m ∈ S_high, (B.filter (fun d ↦ d ∣ m)).card) +
        ∑ m ∈ (andricaSmoothSet n).filter (fun m ↦ ¬ (s + 1) / 2 < maxSmoothDiv n m),
          (B.filter (fun d ↦ d ∣ m)).card :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hhigh_eq : ∑ m ∈ S_high, (B.filter (fun d ↦ d ∣ m)).card =
      S_high.card + ∑ m ∈ S_high, ((B.filter (fun d ↦ d ∣ m)).card - 1) := by
    have hterm : ∀ m ∈ S_high,
        (B.filter (fun d ↦ d ∣ m)).card = 1 + ((B.filter (fun d ↦ d ∣ m)).card - 1) := by
      intro m hm
      rw [Finset.mem_filter] at hm
      have hmI : m ∈ I := (Finset.mem_filter.mp hm.1).1
      have hmI' := Finset.mem_Ioc.mp hmI
      have hm0 : m ≠ 0 := by omega
      obtain ⟨hd_dvd, _, hd_le, _⟩ := maxSmoothDiv_dvd_and_le (n := n) hm0
      have hpos : 1 ≤ (B.filter (fun d ↦ d ∣ m)).card :=
        Finset.card_pos.mpr ⟨maxSmoothDiv n m,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm.2, hd_le⟩, hd_dvd⟩⟩
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hlow_eq :
      ∑ m ∈ (andricaSmoothSet n).filter (fun m ↦ ¬ (s + 1) / 2 < maxSmoothDiv n m),
        (B.filter (fun d ↦ d ∣ m)).card = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_filter] at hm
    have hmI : m ∈ I := (Finset.mem_filter.mp hm.1).1
    have hmI' := Finset.mem_Ioc.mp hmI
    have hm0 : m ≠ 0 := by omega
    obtain ⟨_, _, _, hd_max⟩ := maxSmoothDiv_dvd_and_le (n := n) hm0
    have hemp : B.filter (fun d ↦ d ∣ m) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro d hd
      rw [Finset.mem_filter, Finset.mem_Ioc] at hd
      have hle : d ≤ maxSmoothDiv n m := hd_max d hd.2 hd.1.2
      omega
    rw [hemp, Finset.card_empty]
  set nonSmooth := I \ andricaSmoothSet n
  have hnonSmooth_eq :
      ∑ m ∈ nonSmooth, (B.filter (fun d ↦ d ∣ m)).card =
        (nonSmooth.filter (fun m ↦ ∃ d ∈ B, d ∣ m)).card := by
    have hterm : ∀ m ∈ nonSmooth,
        (B.filter (fun d ↦ d ∣ m)).card = if (∃ d ∈ B, d ∣ m) then 1 else 0 := by
      intro m hm
      rw [Finset.mem_sdiff] at hm
      obtain ⟨hmI, hns⟩ := hm
      obtain ⟨q, ⟨hqP, hsq, hqm⟩, _⟩ := existsUnique_large_prime_dvd_of_not_smooth hmI hns
      set d₀ := m / q
      have hmul : d₀ * q = m := Nat.div_mul_cancel hqm
      have hmI' := Finset.mem_Ioc.mp hmI
      have hU_lt : U < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
      have hd₀_le : d₀ ≤ s + 1 := by nlinarith
      have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hmI'.1
      have hd₀_pos : 0 < d₀ := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, zero_mul] at hmul
        exact hm_pos.ne' hmul.symm
      have hsq' : s + 1 < q := hsq
      have hd_uniq : ∀ d ∈ B.filter (fun d ↦ d ∣ m), d = d₀ := by
        intro d hd
        rw [Finset.mem_filter, Finset.mem_Ioc] at hd
        have hd_pos : 0 < d := by omega
        have hndvd : ¬ q ∣ d := Nat.not_dvd_of_pos_of_lt hd_pos (by omega)
        have hcop : Nat.Coprime d q := (hqP.coprime_iff_not_dvd.mpr hndvd).symm
        have hd_dvd_d₀ : d ∣ d₀ := hcop.dvd_of_dvd_mul_right (hmul ▸ hd.2)
        rcases lt_or_eq_of_le (Nat.le_of_dvd hd₀_pos hd_dvd_d₀) with hlt | heq
        · rcases hd_dvd_d₀ with ⟨k, hk⟩
          have hk2 : 2 ≤ k := by
            rcases k with _ | _ | k'
            · simp at hk; omega
            · simp at hk; omega
            · omega
          have h2d : 2 * d ≤ s + 1 := by
            calc 2 * d = d * 2 := by ring
              _ ≤ d * k := Nat.mul_le_mul_left d hk2
              _ = d₀ := hk.symm
              _ ≤ s + 1 := hd₀_le
          omega
        · exact heq
      split_ifs with hex
      · rcases hex with ⟨d, hdB, hdm⟩
        have hsub : B.filter (fun d ↦ d ∣ m) = {d₀} := by
          ext d'
          simp only [Finset.mem_singleton]
          constructor
          · exact hd_uniq d'
          · rintro rfl
            have heq : d = d₀ := hd_uniq d (Finset.mem_filter.mpr ⟨hdB, hdm⟩)
            exact heq ▸ Finset.mem_filter.mpr ⟨hdB, hdm⟩
        rw [hsub, Finset.card_singleton]
      · have hemp : B.filter (fun d ↦ d ∣ m) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro d hd
          rw [Finset.mem_filter] at hd
          exact hex ⟨d, hd.1, hd.2⟩
        rw [hemp, Finset.card_empty]
    rw [Finset.sum_congr rfl hterm, ← Finset.card_filter]
  set C : Finset (Σ _d : ℕ, ℕ) :=
    B.sigma (fun d ↦ (Finset.Ioc (max (s + 1) (p / d)) (U / d)).filter Nat.Prime)
  have hC_card : C.card =
      ∑ d ∈ B, (Nat.primeCounting (U / d) - Nat.primeCounting (max (s + 1) (p / d))) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    exact card_filter_prime_Ioc _ _
  have hC_bij : C.card = (nonSmooth.filter (fun m ↦ ∃ d ∈ B, d ∣ m)).card := by
    refine Finset.card_bij
      (fun x _ ↦ x.1 * x.2)
      (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
      (fun m hm ↦ ?_)
    · simp only [C, B, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter] at hx
      rcases hx with ⟨⟨hd_gt, hd_le⟩, ⟨hmax, hqU⟩, hqP⟩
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
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hmI, hns⟩, ⟨x.1, Finset.mem_Ioc.mpr ⟨hd_gt, hd_le⟩, dvd_mul_right _ _⟩⟩
    · simp only [C, B, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter] at hx₁ hx₂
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
      rcases hm with ⟨⟨hmI, hns⟩, ⟨d', hd'B, hd'm⟩⟩
      obtain ⟨q, ⟨hqP, hsq, hqm⟩, _⟩ := existsUnique_large_prime_dvd_of_not_smooth hmI hns
      set d := m / q
      have hmul : d * q = m := Nat.div_mul_cancel hqm
      have hmI' := Finset.mem_Ioc.mp hmI
      have hU_lt : U < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
      have hd_le : d ≤ s + 1 := by nlinarith
      have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hmI'.1
      have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, zero_mul] at hmul
        exact hm_pos.ne' hmul.symm
      have hsq' : s + 1 < q := hsq
      have hd'_pos : 0 < d' := by
        rw [Finset.mem_Ioc] at hd'B
        omega
      have hndvd : ¬ q ∣ d' := by
        rw [Finset.mem_Ioc] at hd'B
        exact Nat.not_dvd_of_pos_of_lt hd'_pos (by omega)
      have hcop : Nat.Coprime d' q := (hqP.coprime_iff_not_dvd.mpr hndvd).symm
      have hd'_dvd_d : d' ∣ d := hcop.dvd_of_dvd_mul_right (hmul ▸ hd'm)
      have hd_gt : (s + 1) / 2 < d := by
        have hle : d' ≤ d := Nat.le_of_dvd hd_pos hd'_dvd_d
        rw [Finset.mem_Ioc] at hd'B
        omega
      have hpd : p / d < q := by
        refine (Nat.div_lt_iff_lt_mul hd_pos).mpr ?_
        rw [mul_comm, hmul]
        exact hmI'.1
      have hqU : q ≤ U / d := by
        refine (Nat.le_div_iff_mul_le hd_pos).mpr ?_
        rw [mul_comm, hmul]
        exact hmI'.2
      refine ⟨⟨d, q⟩, ?_, hmul⟩
      simp only [C, B, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter]
      exact ⟨⟨hd_gt, hd_le⟩, ⟨max_lt hsq hpd, hqU⟩, hqP⟩
  omega

/-- **T74.2 (Exact All-`n` Möbius–Buchstab Decomposition on `counterexampleInterval n`)**:
For every `n : ℕ`, the short-interval Mertens jump `∑ m ∈ counterexampleInterval n, μ(m)` decomposes
into `-Δπ(I_n) - ∑_{d=2}^{s+1} μ(d) Δπ(J_d) + ∑_{m ∈ Smooth} μ(m)`. -/
theorem moebius_sum_counterexampleInterval_eq (n : ℕ) :
    (∑ m ∈ counterexampleInterval n, ArithmeticFunction.moebius m) =
      -((Nat.primeCounting (counterexampleUpper n) - Nat.primeCounting (nthPrime n) : ℕ) : ℤ) -
        (∑ d ∈ Finset.Icc 2 (Nat.sqrt (nthPrime n) + 1),
          ArithmeticFunction.moebius d *
            ((Nat.primeCounting (counterexampleUpper n / d) -
              Nat.primeCounting (max (Nat.sqrt (nthPrime n) + 1) (nthPrime n / d)) : ℕ) : ℤ)) +
        ∑ m ∈ andricaSmoothSet n, ArithmeticFunction.moebius m := by
  classical
  set p := nthPrime n
  set s := Nat.sqrt p
  set U := counterexampleUpper n
  set I := counterexampleInterval n
  set nonSmooth := I \ andricaSmoothSet n
  have hsmooth_sub : andricaSmoothSet n ⊆ I := Finset.filter_subset _ _
  have hsplit1 : ∑ m ∈ I, ArithmeticFunction.moebius m =
      (∑ m ∈ nonSmooth, ArithmeticFunction.moebius m) +
        ∑ m ∈ andricaSmoothSet n, ArithmeticFunction.moebius m := by
    rw [← Finset.sum_sdiff hsmooth_sub]
  have hsplit2 : ∑ m ∈ nonSmooth, ArithmeticFunction.moebius m =
      (∑ m ∈ nonSmooth.filter Nat.Prime, ArithmeticFunction.moebius m) +
        ∑ m ∈ nonSmooth.filter (fun m ↦ ¬ m.Prime), ArithmeticFunction.moebius m :=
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
  have hprimes_sum : ∑ m ∈ nonSmooth.filter Nat.Prime, ArithmeticFunction.moebius m =
      -((Nat.primeCounting U - Nat.primeCounting p : ℕ) : ℤ) := by
    have hterm : ∀ m ∈ nonSmooth.filter Nat.Prime,
        ArithmeticFunction.moebius m = (-1 : ℤ) := by
      intro m hm
      exact ArithmeticFunction.moebius_apply_prime (Finset.mem_filter.mp hm).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      hprimes_eq, card_filter_prime_Ioc]
    ring
  set S : Finset (Σ _d : ℕ, ℕ) :=
    (Finset.Icc 2 (s + 1)).sigma
      (fun d ↦ (Finset.Ioc (max (s + 1) (p / d)) (U / d)).filter Nat.Prime)
  have hbij_sum :
      ∑ x ∈ S, ArithmeticFunction.moebius (x.1 * x.2) =
        ∑ m ∈ nonSmooth.filter (fun m ↦ ¬ m.Prime), ArithmeticFunction.moebius m := by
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
      ∑ x ∈ S, ArithmeticFunction.moebius (x.1 * x.2) =
        - ∑ d ∈ Finset.Icc 2 (s + 1),
          ArithmeticFunction.moebius d *
            ((Nat.primeCounting (U / d) - Nat.primeCounting (max (s + 1) (p / d)) : ℕ) : ℤ) := by
    have hterm : ∀ x ∈ S,
        ArithmeticFunction.moebius (x.1 * x.2) = -(ArithmeticFunction.moebius x.1) := by
      intro x hx
      simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc] at hx
      rcases hx with ⟨⟨hd2, hd_le⟩, ⟨hmax, _⟩, hqP⟩
      have hsq : s + 1 < x.2 := lt_of_le_of_lt (le_max_left _ _) hmax
      have hndvd : ¬ x.2 ∣ x.1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      have hcop : Nat.Coprime x.1 x.2 := (hqP.coprime_iff_not_dvd.mpr hndvd).symm
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hqP, mul_neg_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sigma]
    have hinner : ∀ d ∈ Finset.Icc 2 (s + 1),
        (∑ _q ∈ (Finset.Ioc (max (s + 1) (p / d)) (U / d)).filter Nat.Prime,
          -(ArithmeticFunction.moebius d)) =
          -(ArithmeticFunction.moebius d *
            ((Nat.primeCounting (U / d) - Nat.primeCounting (max (s + 1) (p / d)) : ℕ) : ℤ)) := by
      intro d _
      rw [Finset.sum_const, nsmul_eq_mul, card_filter_prime_Ioc]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_neg_distrib]
  rw [hsplit1, hsplit2, hprimes_sum, ← hbij_sum, hS_sum]
  ring

end Andrica
