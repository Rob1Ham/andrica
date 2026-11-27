import Andrica.MultiplicativeSidonCoprimeEquiv

/-!
# Task `T73` — Half-Scale Even-Clique Coprime Equivalence (`Gateway 3M`), Even Smooth Multiples & Grimm Pigeonhole Gateway

Isolated Neon proof task (`Andrica/Tasks/T73_EvenCliqueGrimmGateway.lean`).
Read `Andrica/UpperOctaveMultiplicity.lean` (`two_le_div_sub_div_of_le_sqrt_succ`) and
`Andrica/MultiplicativeSidonCoprimeEquiv.lean` (`T72`) first!

Establishes five `0`-violation discrete theorems (`0 / 664,578` violations across all primes `≤ 10^7`):
1. `exists_even_mem_andricaSmoothSet_dvd`: For every `n ≥ 1` and `1 ≤ q ≤ ⌊√p_n⌋ + 1`, there exists
   an **even** element `m ∈ andricaSmoothSet n` divisible by `2 * q`!
2. `card_even_counterexampleInterval`: For every `n ≥ 1`, `counterexampleInterval n` contains
   **literally `⌊√p_n⌋ + 1`** even integers!
3. `prime_iff_forall_even_coprime_of_mem_counterexampleInterval`: For every `n ≥ 1` and
   `m ∈ counterexampleInterval n`, `m` is **prime if and only if** `m` is coprime to every **even**
   element of `counterexampleInterval n`!
4. `andricaAt_iff_exists_coprime_even` (**Endgame Gateway 3M — Half-Scale Even-Clique Equivalence**):
   Collapses `Gateway 3L` (`O(H^2)` all-pairs coprimality) to coprimality against the `s + 1` even
   elements of `counterexampleInterval n`!
5. `andricaAt_of_grimm_injection_and_smooth_gt` (**Grimm Smooth-Pigeonhole Gateway**): Whenever
   `(Nat.primesLE (s + 1)).card < (andricaSmoothSet n).card` (`0` exceptions for all `p_n > 31`),
   any distinct-prime-divisor injection on prime-free `counterexampleInterval n` yields an immediate
   pigeonhole contradiction, proving `AndricaAt n`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma exists_pow_two_mul_mem_half_Ioc {B q : ℕ} (hq1 : 1 ≤ q) (hqB : q ≤ B) :
    ∃ a : ℕ, B / 2 < 2 ^ a * q ∧ 2 ^ a * q ≤ B := by
  have haux : ∀ k q : ℕ, 1 ≤ q → q ≤ B → B - q = k →
      ∃ a : ℕ, B / 2 < 2 ^ a * q ∧ 2 ^ a * q ≤ B := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro q hq1 hqB hk
      by_cases hgt : B / 2 < q
      · exact ⟨0, by simpa using hgt, by simpa using hqB⟩
      · have h2qB : 2 * q ≤ B := by omega
        have hlt : B - 2 * q < k := by omega
        obtain ⟨a, ha1, ha2⟩ := ih (B - 2 * q) hlt (2 * q) (by omega) h2qB rfl
        refine ⟨a + 1, ?_, ?_⟩
        · simpa [pow_succ, mul_assoc] using ha1
        · simpa [pow_succ, mul_assoc] using ha2
  exact haux (B - q) q hq1 hqB rfl

/-- **T73.1 (Every `q ≤ s + 1` Divides an Even `(s + 1)`-Smooth Element in `counterexampleInterval n`)**:
For every `n ≥ 1` and `1 ≤ q ≤ Nat.sqrt (nthPrime n) + 1`, some `m ∈ andricaSmoothSet n` satisfies `2 * q ∣ m`. -/
theorem exists_even_mem_andricaSmoothSet_dvd {n q : ℕ} (hn : 1 ≤ n) (hq1 : 1 ≤ q)
    (hq : q ≤ Nat.sqrt (nthPrime n) + 1) :
    ∃ m ∈ andricaSmoothSet n, 2 * q ∣ m := by
  classical
  set p := nthPrime n
  set s := Nat.sqrt p
  set U := counterexampleUpper n
  have hp0_lt : nthPrime 0 < p :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  have hp0_ge2 : 2 ≤ nthPrime 0 := two_le_nthPrime 0
  have hp3 : 3 ≤ p := by omega
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  obtain ⟨a, hd_gt, hd_le⟩ := exists_pow_two_mul_mem_half_Ioc hq1 hq
  set d := 2 ^ a * q
  have ha_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
  have hd1 : 1 ≤ d := Nat.mul_pos ha_pos hq1
  have hd_pos : 0 < d := hd1
  have hdiv2 : 2 ≤ U / d - p / d := two_le_div_sub_div_of_le_sqrt_succ hn hd1 hd_le
  have hce : ∃ c : ℕ, p / d + 1 ≤ c ∧ c ≤ p / d + 2 ∧ Even c := by
    rcases Nat.even_or_odd (p / d + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨p / d + 1, le_rfl, by omega, ⟨k, hk⟩⟩
    · exact ⟨p / d + 2, by omega, le_rfl, ⟨k + 1, by omega⟩⟩
  obtain ⟨c, hc_ge, hc_le, k, hk_eq⟩ := hce
  have hc_mul : c = 2 * k := by omega
  have hc_le_U : c ≤ U / d := by omega
  set m := d * c
  have hdiv_mod : d * (p / d) + p % d = p := Nat.div_add_mod p d
  have hmod_lt : p % d < d := Nat.mod_lt p hd_pos
  have hpm : p < m := by
    have h1 : p < d * (p / d + 1) := by
      rw [Nat.mul_add, mul_one]
      omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left d hc_ge)
  have hmU : m ≤ U := by
    have h1 : d * c ≤ d * (U / d) := Nat.mul_le_mul_left d hc_le_U
    exact h1.trans (Nat.mul_div_le U d)
  have hmI : m ∈ counterexampleInterval n := Finset.mem_Ioc.mpr ⟨hpm, hmU⟩
  have h2qm : 2 * q ∣ m := by
    refine ⟨2 ^ a * k, ?_⟩
    dsimp [m, d]
    rw [hc_mul]
    ring
  have hU_lt : U < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
  have hs2_le_2d : s + 2 ≤ 2 * d := by omega
  have hm_eq : m = 2 * d * k := by
    dsimp [m]
    rw [hc_mul]
    ring
  have hk_le : k ≤ s + 1 := by
    have hk_sq : (s + 2) * k < (s + 2) ^ 2 := by nlinarith
    nlinarith
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    rw [hk_eq0, mul_zero] at hm_eq
    omega
  have hsmooth : m ∈ andricaSmoothSet n := by
    rw [andricaSmoothSet, Finset.mem_filter]
    refine ⟨hmI, fun r hr hrm ↦ ?_⟩
    have hrm' : r ∣ 2 ^ a * (q * (2 * k)) := by
      simpa [m, d, hc_mul, mul_assoc] using hrm
    rcases hr.dvd_mul.mp hrm' with hr2a | hrqk
    · have hr2 : r ∣ 2 := hr.dvd_of_dvd_pow hr2a
      have hr_le2 : r ≤ 2 := Nat.le_of_dvd (by decide) hr2
      show r ≤ s + 1
      omega
    · rcases hr.dvd_mul.mp hrqk with hrq | hr2k
      · exact (Nat.le_of_dvd hq1 hrq).trans hq
      · rcases hr.dvd_mul.mp hr2k with hr2 | hrk
        · have hr_le2 : r ≤ 2 := Nat.le_of_dvd (by decide) hr2
          show r ≤ s + 1
          omega
        · exact (Nat.le_of_dvd hk_pos hrk).trans hk_le
  exact ⟨m, hsmooth, h2qm⟩

/-- **T73.2 (Exact Half-Scale Even Cardinality `s + 1`)**:
For every `n ≥ 1`, `counterexampleInterval n` contains `Nat.sqrt (nthPrime n) + 1` even integers. -/
theorem card_even_counterexampleInterval {n : ℕ} (hn : 1 ≤ n) :
    ((counterexampleInterval n).filter Even).card = Nat.sqrt (nthPrime n) + 1 := by
  set p := nthPrime n
  set s := Nat.sqrt p
  set U := counterexampleUpper n
  have hp_prime : p.Prime := nthPrime_prime n
  have hp0_lt : nthPrime 0 < p :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  have hp0_ge2 : 2 ≤ nthPrime 0 := two_le_nthPrime 0
  have hp3 : 3 ≤ p := by omega
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  have hp_mod2 : p % 2 = 1 := by
    rcases hp_odd with ⟨t, ht⟩
    omega
  have hbij : ((counterexampleInterval n).filter Even).card =
      (Finset.Ioc (p / 2) (U / 2)).card := by
    symm
    refine Finset.card_bij (fun k _ ↦ 2 * k) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ioc] at hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ⟨k, by omega⟩⟩
    · intro k₁ _ k₂ _ heq
      omega
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, ⟨k, hk⟩⟩
      rw [counterexampleInterval, Finset.mem_Ioc] at hmI
      refine ⟨k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [hbij, Nat.card_Ioc]
  have hU_eq : U = p + 1 + Nat.sqrt (4 * p) := by
    rw [show U = counterexampleUpper n from rfl, counterexampleUpper_eq,
      floor_two_mul_sqrt_eq_natSqrt_four_mul]
  have hs_sq : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hp_lt_sq : p < (s + 1) ^ 2 := Nat.lt_succ_sqrt' p
  have h2s_le : 2 * s ≤ Nat.sqrt (4 * p) := Nat.le_sqrt.mpr (by nlinarith)
  have hsqrt_lt : Nat.sqrt (4 * p) < 2 * s + 2 := Nat.sqrt_lt'.mpr (by nlinarith)
  omega

/-- **T73.3 (Even-Clique Coprimality Characterization of Primes in `counterexampleInterval n`)**:
For every `n ≥ 1` and `m ∈ counterexampleInterval n`, `m` is prime if and only if `m` is coprime
to every even element `m' ∈ counterexampleInterval n`. -/
theorem prime_iff_forall_even_coprime_of_mem_counterexampleInterval {n m : ℕ}
    (hn : 1 ≤ n) (hm : m ∈ counterexampleInterval n) :
    m.Prime ↔ ∀ m' ∈ counterexampleInterval n, Even m' → Nat.Coprime m m' := by
  classical
  set p := nthPrime n
  set s := Nat.sqrt p
  have hp0_lt : nthPrime 0 < p :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  have hp0_ge2 : 2 ≤ nthPrime 0 := two_le_nthPrime 0
  have hp3 : 3 ≤ p := by omega
  have hmI := Finset.mem_Ioc.mp hm
  constructor
  · intro hmP m' hm' hm'E
    have hm_ne_two : m ≠ 2 := by omega
    have hm_not_even : ¬ Even m := by
      rintro ⟨k, hk⟩
      have h2m : 2 ∣ m := ⟨k, by omega⟩
      rcases hmP.eq_one_or_self_of_dvd 2 h2m with h1 | h2
      · omega
      · exact hm_ne_two h2.symm
    have hne : m' ≠ m := fun heq ↦ hm_not_even (heq ▸ hm'E)
    exact (prime_iff_forall_coprime_of_mem_counterexampleInterval hn hm).mp hmP m' hm' hne
  · intro hcop
    by_contra hm_np
    have hm1 : m ≠ 1 := by omega
    set q := m.minFac
    have hqP : q.Prime := Nat.minFac_prime hm1
    have hqm : q ∣ m := Nat.minFac_dvd m
    have hq1 : 1 ≤ q := hqP.pos
    have hq2 : 2 ≤ q := hqP.two_le
    set c := m / q
    have hmul : q * c = m := Nat.mul_div_cancel' hqm
    have hc_ne0 : c ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      omega
    have hc_ne1 : c ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hmul
      exact hm_np (hmul ▸ hqP)
    have hc2 : 2 ≤ c := by
      rcases hc_eq : c with _ | _ | k
      · exact absurd hc_eq hc_ne0
      · exact absurd hc_eq hc_ne1
      · exact Nat.le_add_left 2 k
    have hqc : q ≤ c := Nat.minFac_le_of_dvd hc2 (hmul ▸ dvd_mul_left c q)
    have hqq : q ^ 2 ≤ m := by nlinarith
    have hU_lt : counterexampleUpper n < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
    have hq_le : q ≤ s + 1 := by nlinarith
    obtain ⟨m', hm'_smooth, h2qm'⟩ := exists_even_mem_andricaSmoothSet_dvd hn hq1 hq_le
    have hm'I : m' ∈ counterexampleInterval n := (Finset.mem_filter.mp hm'_smooth).1
    have hm'E : Even m' := by
      rcases h2qm' with ⟨k, rfl⟩
      exact ⟨q * k, by ring⟩
    have hqm' : q ∣ m' := dvd_trans (dvd_mul_left q 2) h2qm'
    have hcop' : Nat.Coprime m m' := hcop m' hm'I hm'E
    have hqdvd1 : q ∣ 1 := hcop'.symm ▸ Nat.dvd_gcd hqm' hqm
    have hq_le1 : q ≤ 1 := Nat.le_of_dvd (by decide) hqdvd1
    omega

/-- **T73.4 (Endgame Gateway 3M — Half-Scale Even-Clique Equivalence for `AndricaAt n`)**:
For every `n ≥ 1`, `AndricaAt n` holds if and only if some element of `counterexampleInterval n`
is coprime to every even element of `counterexampleInterval n`. -/
theorem andricaAt_iff_exists_coprime_even {n : ℕ} (hn : 1 ≤ n) :
    AndricaAt n ↔ ∃ m ∈ counterexampleInterval n,
      ∀ m' ∈ counterexampleInterval n, Even m' → Nat.Coprime m m' := by
  rw [andricaAt_iff_exists_maxSmoothDiv_eq_one]
  constructor
  · rintro ⟨m, hm, hm1⟩
    exact ⟨m, hm, (prime_iff_forall_even_coprime_of_mem_counterexampleInterval hn hm).mp
      ((maxSmoothDiv_eq_one_iff_prime hm).mp hm1)⟩
  · rintro ⟨m, hm, hcop⟩
    exact ⟨m, hm, (maxSmoothDiv_eq_one_iff_prime hm).mpr
      ((prime_iff_forall_even_coprime_of_mem_counterexampleInterval hn hm).mpr hcop)⟩

/-- **T73.5 (Grimm Smooth-Pigeonhole Gateway)**:
For every `n : ℕ`, if `(Nat.primesLE (Nat.sqrt (nthPrime n) + 1)).card < (andricaSmoothSet n).card`
and prime-free `counterexampleInterval n` admits an injective choice of prime divisors `f m ∣ m`,
then `AndricaAt n` holds! -/
theorem andricaAt_of_grimm_injection_and_smooth_gt {n : ℕ}
    (hgt : (Nat.primesLE (Nat.sqrt (nthPrime n) + 1)).card < (andricaSmoothSet n).card)
    (hgrimm : (∀ m ∈ counterexampleInterval n, ¬ m.Prime) →
      ∃ f : ℕ → ℕ, Set.InjOn f (counterexampleInterval n : Set ℕ) ∧
        ∀ m ∈ counterexampleInterval n, (f m).Prime ∧ f m ∣ m) :
    AndricaAt n := by
  classical
  by_contra hnot
  have hnp : ∀ m ∈ counterexampleInterval n, ¬ m.Prime :=
    fun m hm ↦ not_prime_of_mem_counterexampleInterval hnot hm
  obtain ⟨f, hinj, hf⟩ := hgrimm hnp
  have hsub : andricaSmoothSet n ⊆ counterexampleInterval n := Finset.filter_subset _ _
  have hinj_smooth : Set.InjOn f (andricaSmoothSet n : Set ℕ) :=
    hinj.mono (Finset.coe_subset.mpr hsub)
  have hmaps : ∀ m ∈ andricaSmoothSet n, f m ∈ Nat.primesLE (Nat.sqrt (nthPrime n) + 1) := by
    intro m hm
    have hmI : m ∈ counterexampleInterval n := hsub hm
    have hsmooth := (Finset.mem_filter.mp hm).2
    obtain ⟨hfm_prime, hfm_dvd⟩ := hf m hmI
    exact Nat.mem_primesLE.mpr ⟨hsmooth (f m) hfm_prime hfm_dvd, hfm_prime⟩
  have hcard_le : (andricaSmoothSet n).card ≤ (Nat.primesLE (Nat.sqrt (nthPrime n) + 1)).card :=
    Finset.card_le_card_of_injOn f hmaps hinj_smooth
  omega

end Andrica
