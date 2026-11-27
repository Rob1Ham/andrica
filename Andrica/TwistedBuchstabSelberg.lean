import Andrica.ExactBuchstabEquiv
import Mathlib.NumberTheory.Divisors

/-!
# Task `T61` — Exact Twisted Buchstab–Selberg Identity & All-`n` `↔` Gateway (`Gateway 3K`)

Isolated Neon proof task (`Andrica/Tasks/T61_TwistedBuchstabSelberg.lean`).
Read `Andrica/ExactBuchstabEquiv.lean` (`primeCounting_jump_add_smooth_add_cofactor_eq_andricaSpan`)
and `research/mathlib_kb/17_wave14_cubic_sparsity_maxsmoothdiv_2m.md` first!

Generalizes `ExactBuchstabEquiv.lean` (`T49.3`–`T49.4`, which is the special case `R = 1` / `lam = single 1 1`)
to **arbitrary Selberg squared divisor weights** `W m := (∑ d ∈ m.divisors.filter (· ≤ R), lam d) ^ 2`
(`lam 1 = 1`, `R ≤ Nat.sqrt (nthPrime n) + 1`):
- For every prime `q ∈ counterexampleInterval n`, the only divisor of `q` in `[1, R]` is `1` (since
  `R ≤ s + 1 ≤ p_n < q`), so `W q = (lam 1) ^ 2 = 1`!
- For every semiprime-cofactor integer `c * q ∈ counterexampleInterval n \ andricaSmoothSet n`
  (`2 ≤ c ≤ s + 1 < q` prime), every divisor `d ∣ c * q` with `d ≤ R ≤ s + 1 < q` is coprime to `q` and
  hence divides `c` (`Nat.Coprime.dvd_of_dvd_mul_right`), so `d ∈ (c * q).divisors.filter (· ≤ R) ↔
  d ∈ c.divisors.filter (· ≤ R)`, giving `W (c * q) = W c`!
This annihilates the `1.0 * H` unweighted composite-density barrier down to `~ 0.67` at `R = ⌊p_n^{1/4}⌋`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Classical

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

/-- **T61.1 (Exact All-`n` Twisted Buchstab–Selberg Identity)**:
For every `n R : ℕ` with `R ≤ Nat.sqrt (nthPrime n) + 1` and any real weights `lam : ℕ → ℝ` with
`lam 1 = 1`, twisting `counterexampleInterval n` by `W m = (∑_{d ∣ m, d ≤ R} lam d) ^ 2` preserves
exact weight `1` on primes in `(p_n, U_n]` and factors `W (c * q) = W c` across all cofactor primes `q > s + 1`! -/
theorem twisted_buchstab_selberg_eq (n R : ℕ) (hR1 : 1 ≤ R) (hR : R ≤ Nat.sqrt (nthPrime n) + 1)
    (lam : ℕ → ℝ) (hlam1 : lam 1 = 1) :
    let W : ℕ → ℝ := fun m ↦ (∑ d ∈ m.divisors.filter (fun d ↦ d ≤ R), lam d) ^ 2
    ((Nat.primeCounting (counterexampleUpper n) - Nat.primeCounting (nthPrime n) : ℕ) : ℝ) +
      (∑ m ∈ andricaSmoothSet n, W m) +
      (∑ c ∈ Finset.Icc 2 (Nat.sqrt (nthPrime n) + 1),
        W c * ((Nat.primeCounting (counterexampleUpper n / c) -
          Nat.primeCounting (max (Nat.sqrt (nthPrime n) + 1) (nthPrime n / c)) : ℕ) : ℝ)) =
      ∑ m ∈ counterexampleInterval n, W m := by
  intro W
  set p := nthPrime n
  set s := Nat.sqrt p
  set U := counterexampleUpper n
  set I := counterexampleInterval n
  set nonSmooth := I \ andricaSmoothSet n
  have hsmooth_sub : andricaSmoothSet n ⊆ I := by
    unfold andricaSmoothSet
    exact Finset.filter_subset _ _
  have hsplit1 : (∑ m ∈ nonSmooth, W m) + (∑ m ∈ andricaSmoothSet n, W m) = ∑ m ∈ I, W m :=
    Finset.sum_sdiff hsmooth_sub
  have hsplit2 :
      (∑ m ∈ nonSmooth.filter Nat.Prime, W m) +
        (∑ m ∈ nonSmooth.filter (fun m ↦ ¬ m.Prime), W m) = ∑ m ∈ nonSmooth, W m :=
    Finset.sum_filter_add_sum_filter_not nonSmooth Nat.Prime W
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
      (∑ m ∈ nonSmooth.filter Nat.Prime, W m) =
        ((Nat.primeCounting U - Nat.primeCounting p : ℕ) : ℝ) := by
    have hconst : ∀ m ∈ nonSmooth.filter Nat.Prime, W m = 1 := by
      intro m hm
      rw [hprimes_eq, Finset.mem_filter, Finset.mem_Ioc] at hm
      rcases hm with ⟨⟨hpm, _⟩, hmP⟩
      have hdiv : m.divisors.filter (fun d ↦ d ≤ R) = {1} := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hdm, _⟩, hdR⟩
          rcases hmP.eq_one_or_self_of_dvd d hdm with rfl | rfl
          · rfl
          · have hs_le : s + 1 ≤ p := sqrt_succ_le_nthPrime n
            omega
        · rintro rfl
          exact ⟨⟨one_dvd m, hmP.ne_zero⟩, hR1⟩
      simp [W, hdiv, hlam1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one, hprimes_eq,
      card_filter_prime_Ioc]
  set S : Finset (Σ _c : ℕ, ℕ) :=
    (Finset.Icc 2 (s + 1)).sigma
      (fun c ↦ (Finset.Ioc (max (s + 1) (p / c)) (U / c)).filter Nat.Prime)
  have hbij : (∑ x ∈ S, W x.1) = ∑ m ∈ nonSmooth.filter (fun m ↦ ¬ m.Prime), W m := by
    refine Finset.sum_bij
      (fun x _ ↦ x.1 * x.2)
      (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
      (fun m hm ↦ ?_)
      (fun x hx ↦ ?_)
    · simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc] at hx
      rcases hx with ⟨⟨hc2, _⟩, ⟨hmax, hqU⟩, hqP⟩
      have hc_pos : 0 < x.1 := by omega
      have hsq : s + 1 < x.2 := lt_of_le_of_lt (le_max_left _ _) hmax
      have hpc : p / x.1 < x.2 := lt_of_le_of_lt (le_max_right _ _) hmax
      have hpm : p < x.1 * x.2 := by
        rw [mul_comm]
        exact (Nat.div_lt_iff_lt_mul hc_pos).mp hpc
      have hmU : x.1 * x.2 ≤ U := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hc_pos).mp hqU
      have hmI : x.1 * x.2 ∈ I := Finset.mem_Ioc.mpr ⟨hpm, hmU⟩
      have hns : x.1 * x.2 ∉ andricaSmoothSet n := by
        intro hmem
        rw [andricaSmoothSet, Finset.mem_filter] at hmem
        have hle : x.2 ≤ s + 1 := hmem.2 x.2 hqP (dvd_mul_left x.2 x.1)
        omega
      have hnp : ¬ (x.1 * x.2).Prime := Nat.not_prime_mul (by omega) (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hmI, hns⟩, hnp⟩
    · simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc] at hx₁ hx₂
      rcases hx₁ with ⟨⟨hc₁, _⟩, ⟨hmax₁, hqU₁⟩, hqP₁⟩
      rcases hx₂ with ⟨⟨hc₂, _⟩, ⟨hmax₂, hqU₂⟩, hqP₂⟩
      have hc₁_pos : 0 < x₁.1 := by omega
      have hpc₁ : p / x₁.1 < x₁.2 := lt_of_le_of_lt (le_max_right _ _) hmax₁
      have hpm₁ : p < x₁.1 * x₁.2 := by
        rw [mul_comm]
        exact (Nat.div_lt_iff_lt_mul hc₁_pos).mp hpc₁
      have hmU₁ : x₁.1 * x₁.2 ≤ U := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hc₁_pos).mp hqU₁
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
      set c := m / q
      refine ⟨⟨c, q⟩, ?_, Nat.div_mul_cancel hqm⟩
      have hmI' := Finset.mem_Ioc.mp hmI
      have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hmI'.1
      have hmul : c * q = m := Nat.div_mul_cancel hqm
      have hc_ne_zero : c ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hmul
        omega
      have hc_ne_one : c ≠ 1 := by
        intro h1
        rw [h1, one_mul] at hmul
        exact hm_np (hmul ▸ hqP)
      have hc_ge2 : 2 ≤ c := by
        rcases hc_eq : c with _ | _ | k
        · exact absurd hc_eq hc_ne_zero
        · exact absurd hc_eq hc_ne_one
        · exact Nat.le_add_left 2 k
      have hU_lt : U < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
      have hc_le : c ≤ s + 1 := by nlinarith
      have hc_pos : 0 < c := by omega
      have hpc : p / c < q := by
        refine (Nat.div_lt_iff_lt_mul hc_pos).mpr ?_
        rw [mul_comm, hmul]
        exact hmI'.1
      have hqU : q ≤ U / c := by
        refine (Nat.le_div_iff_mul_le hc_pos).mpr ?_
        rw [mul_comm, hmul]
        exact hmI'.2
      simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hc_ge2, hc_le⟩, ⟨max_lt hsq hpc, hqU⟩, hqP⟩
    · simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc] at hx
      rcases hx with ⟨⟨hc2, _⟩, ⟨hmax, _⟩, hqP⟩
      have hsq : s + 1 < x.2 := lt_of_le_of_lt (le_max_left _ _) hmax
      have hdvd_eq : (x.1 * x.2).divisors.filter (fun d ↦ d ≤ R) =
          x.1.divisors.filter (fun d ↦ d ≤ R) := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hd_mul, hmul0⟩, hdR⟩
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_mul (Nat.pos_of_ne_zero hmul0)
          have hndvd : ¬ x.2 ∣ d := Nat.not_dvd_of_pos_of_lt hd_pos (by omega)
          have hcop : Nat.Coprime d x.2 := (hqP.coprime_iff_not_dvd.mpr hndvd).symm
          exact ⟨⟨hcop.dvd_of_dvd_mul_right hd_mul, by omega⟩, hdR⟩
        · rintro ⟨⟨hd_c, _⟩, hdR⟩
          exact ⟨⟨dvd_mul_of_dvd_left hd_c x.2, mul_ne_zero (by omega) hqP.ne_zero⟩, hdR⟩
      simp [W, hdvd_eq]
  have hS_sum :
      (∑ x ∈ S, W x.1) =
        ∑ c ∈ Finset.Icc 2 (s + 1),
          W c * ((Nat.primeCounting (U / c) - Nat.primeCounting (max (s + 1) (p / c)) : ℕ) : ℝ) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm, card_filter_prime_Ioc]
  linarith

/-- **T61.2 (Endgame Gateway 3K — Exact All-`n` Twisted Buchstab–Selberg `↔` Equivalence)**:
For every `n R : ℕ` (`1 ≤ R ≤ s + 1`) and `lam : ℕ → ℝ` (`lam 1 = 1`), `AndricaAt n` holds **if and only if**
the `W`-weighted smooth + cofactor sum is strictly less than `∑_{m ∈ counterexampleInterval n} W m`! -/
theorem andricaAt_iff_twisted_smooth_add_cofactor_lt (n R : ℕ)
    (hR1 : 1 ≤ R) (hR : R ≤ Nat.sqrt (nthPrime n) + 1) (lam : ℕ → ℝ) (hlam1 : lam 1 = 1) :
    let W : ℕ → ℝ := fun m ↦ (∑ d ∈ m.divisors.filter (fun d ↦ d ≤ R), lam d) ^ 2
    AndricaAt n ↔
      (∑ m ∈ andricaSmoothSet n, W m) +
        (∑ c ∈ Finset.Icc 2 (Nat.sqrt (nthPrime n) + 1),
          W c * ((Nat.primeCounting (counterexampleUpper n / c) -
            Nat.primeCounting (max (Nat.sqrt (nthPrime n) + 1) (nthPrime n / c)) : ℕ) : ℝ)) <
        ∑ m ∈ counterexampleInterval n, W m := by
  intro W
  have hEq := twisted_buchstab_selberg_eq n R hR1 hR lam hlam1
  dsimp only at hEq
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
  constructor
  · intro hpos
    have hposR :
        (0 : ℝ) < ((Nat.primeCounting (counterexampleUpper n) - Nat.primeCounting (nthPrime n) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr hpos
    linarith
  · intro hlt
    have hposR :
        (0 : ℝ) < ((Nat.primeCounting (counterexampleUpper n) - Nat.primeCounting (nthPrime n) : ℕ) : ℝ) := by
      linarith
    exact Nat.cast_pos.mp hposR

end Andrica
