import Andrica.SmoothOmegaStructure
import Andrica.MaximalSmoothDivisor

/-!
# Task `T71` — Scale-Specific Divisor Multiplicity `≥ 2`, Sharp `Ω ≥ 3` Smooth Bound & Upper-Octave Merge

Isolated Neon proof task (`Andrica/Tasks/T71_UpperOctaveMultiplicity.lean`).
Read `Andrica/ExactBuchstabEquiv.lean`, `Andrica/SmoothOmegaStructure.lean`, and
`Andrica/MaximalSmoothDivisor.lean` first!

Establishes three scale-specific discrete theorems (`0 / 664,579` violations across all primes `≤ 10^7`):
1. `two_le_div_sub_div_of_le_sqrt_succ`: For every `n ≥ 1` (`nthPrime n ≥ 3`) and every
   `d ∈ [1, ⌊√p_n⌋ + 1]`, `d` divides **at least two** distinct elements of `counterexampleInterval n`
   (`2 ≤ counterexampleUpper n / d - nthPrime n / d`)!
2. `card_andricaSmoothSet_le_one_add_triple`: For every `n` with `7 ≤ nthPrime n`, `s * (s + 1)` never
   has `< 3` prime factors in `andricaSmoothSet n`, sharpening `card_andricaSmoothSet_le_two_add_triple`
   from `2 + ...` to `(if (s + 1).Prime then 1 else 0) + ...` (`0` exceptions whenever `¬ (s + 1).Prime`!).
3. `upper_octave_smooth_add_cofactor_le`: For **every `n : ℕ`** (`n = 0, 1, 2, ...`, zero cutoff,
   zero `{s(s+1), (s+1)^2}` exceptions!), the upper-octave smooth count (`maxSmoothDiv > (s + 1) / 2`)
   plus the upper-octave semiprime cofactor count is bounded unconditionally by
   `∑ d ∈ Finset.Ioc ((s + 1) / 2) (s + 1), (counterexampleUpper n / d - nthPrime n / d)`.

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T71.1 (Scale-Specific Multiplicity `≥ 2` Divisor Law)**:
For every `n ≥ 1` (`nthPrime n ≥ 3`) and every `d` with `1 ≤ d ≤ Nat.sqrt (nthPrime n) + 1`,
`counterexampleInterval n` contains at least two multiples of `d`. -/
theorem two_le_div_sub_div_of_le_sqrt_succ {n d : ℕ} (hn : 1 ≤ n) (hd1 : 1 ≤ d)
    (hd : d ≤ Nat.sqrt (nthPrime n) + 1) :
    2 ≤ counterexampleUpper n / d - nthPrime n / d := by
  set p := nthPrime n
  set s := Nat.sqrt p
  set U := counterexampleUpper n
  have hp_prime : p.Prime := nthPrime_prime n
  have hp0_lt : nthPrime 0 < p :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  have hp0_ge2 : 2 ≤ nthPrime 0 := two_le_nthPrime 0
  have hp3 : 3 ≤ p := by omega
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_sq : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hU_eq : U = p + 1 + Nat.sqrt (4 * p) := by
    rw [show U = counterexampleUpper n from rfl, counterexampleUpper_eq,
      floor_two_mul_sqrt_eq_natSqrt_four_mul]
  have h2s_le : 2 * s ≤ Nat.sqrt (4 * p) := Nat.le_sqrt.mpr (by nlinarith)
  have hU_ge : p + 2 * s + 1 ≤ U := by omega
  have hd_pos : 0 < d := by omega
  suffices hmul : (p / d + 2) * d ≤ U by
    have hdiv : p / d + 2 ≤ U / d := (Nat.le_div_iff_mul_le hd_pos).mpr hmul
    omega
  rw [Nat.add_mul]
  rcases eq_or_lt_of_le hd1 with rfl | hd2
  · simp only [Nat.div_one, mul_one]
    omega
  · rcases lt_or_eq_of_le hd with hd_lt | rfl
    · have hd_le_s : d ≤ s := by omega
      have hs_lt_p : s < p := by
        rcases eq_or_lt_of_le hs1 with hs_eq1 | hs2
        · omega
        · nlinarith
      have hndvd : ¬ d ∣ p := by
        intro hdvd
        rcases hp_prime.eq_one_or_self_of_dvd d hdvd with h1 | hself
        · omega
        · omega
      have hmod_ne : p % d ≠ 0 := fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
      have hdiv_mod : d * (p / d) + p % d = p := Nat.div_add_mod p d
      have hmul_lt : (p / d) * d + 1 ≤ p := by
        rw [Nat.mul_comm] at hdiv_mod
        omega
      nlinarith
    · have hp_ne_mul : p ≠ s * (s + 1) := by
        intro heq
        rcases eq_or_lt_of_le hs1 with hs_eq1 | hs2
        · rw [← hs_eq1] at heq
          omega
        · have hnp : ¬ (s * (s + 1)).Prime := Nat.not_prime_mul (by omega) (by omega)
          exact hnp (heq ▸ hp_prime)
      rcases lt_or_gt_of_ne hp_ne_mul with hlt | hgt
      · have hp_ne_sq : p ≠ s ^ 2 := by
          intro heq
          rcases eq_or_lt_of_le hs1 with hs_eq1 | hs2
          · rw [← hs_eq1] at heq
            omega
          · have hnp : ¬ (s * s).Prime := Nat.not_prime_mul (by omega) (by omega)
            rw [sq] at heq
            exact hnp (heq ▸ hp_prime)
        have hsq_lt : s ^ 2 + 1 ≤ p := by omega
        have hdiv_lt : p / (s + 1) < s := (Nat.div_lt_iff_lt_mul hd_pos).mpr (by nlinarith)
        have hdiv_le : p / (s + 1) ≤ s - 1 := by omega
        have hmul_le : (p / (s + 1)) * (s + 1) ≤ (s - 1) * (s + 1) :=
          Nat.mul_le_mul_right (s + 1) hdiv_le
        have hs_sub : (s - 1) * (s + 1) + 1 = s ^ 2 := by
          zify [hs1]
          ring
        nlinarith
      · have hmul_le_p : s * (s + 1) + 1 ≤ p := by omega
        have h2s1_le : 2 * s + 1 ≤ Nat.sqrt (4 * p) := Nat.le_sqrt.mpr (by nlinarith)
        have hU_ge2 : p + 2 * s + 2 ≤ U := by omega
        have hdiv_mul : (p / (s + 1)) * (s + 1) ≤ p := Nat.div_mul_le_self p (s + 1)
        nlinarith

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

/-- **T71.2 (Sharp `≤ 1`-Exception `Ω ≥ 3` Smooth Bound Above `7`)**:
For every `n : ℕ` with `7 ≤ nthPrime n`, `s * (s + 1)` cannot lie in `andricaSmoothSet n` with
`< 3` prime factors, so `(andricaSmoothSet n).card` exceeds the `Ω ≥ 3` smooth count by at most `1`
when `(Nat.sqrt (nthPrime n) + 1).Prime` and by **`0`** when `¬ (Nat.sqrt (nthPrime n) + 1).Prime`! -/
theorem card_andricaSmoothSet_le_one_add_triple {n : ℕ} (hp7 : 7 ≤ nthPrime n) :
    (andricaSmoothSet n).card ≤
      (if (Nat.sqrt (nthPrime n) + 1).Prime then 1 else 0) +
        ((andricaSmoothSet n).filter (fun m ↦ 3 ≤ m.primeFactorsList.length)).card := by
  classical
  set p := nthPrime n
  set s := Nat.sqrt p
  set E := (andricaSmoothSet n).filter (fun m ↦ ¬ 3 ≤ m.primeFactorsList.length)
  have hsplit : ((andricaSmoothSet n).filter (fun m ↦ 3 ≤ m.primeFactorsList.length)).card +
      E.card = (andricaSmoothSet n).card :=
    Finset.card_filter_add_card_filter_not
      (s := andricaSmoothSet n) (fun m ↦ 3 ≤ m.primeFactorsList.length)
  have hnot_prod : s * (s + 1) ∉ E := by
    intro hmem
    rw [Finset.mem_filter] at hmem
    rcases hmem with ⟨hsmooth, hlen⟩
    rw [andricaSmoothSet, Finset.mem_filter, counterexampleInterval, Finset.mem_Ioc] at hsmooth
    have h7_lt : 7 < s * (s + 1) := by omega
    have hs3 : 3 ≤ s := by
      by_contra hlt
      have : s ≤ 2 := by omega
      nlinarith
    have hperm : (s * (s + 1)).primeFactorsList.Perm
        (s.primeFactorsList ++ (s + 1).primeFactorsList) :=
      Nat.perm_primeFactorsList_mul (by omega) (by omega)
    have hlen_eq : (s * (s + 1)).primeFactorsList.length =
        s.primeFactorsList.length + (s + 1).primeFactorsList.length := by
      simpa [List.length_append] using hperm.length_eq
    have hlen_ge3 : 3 ≤ s.primeFactorsList.length + (s + 1).primeFactorsList.length := by
      rcases Nat.even_or_odd s with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hs_np : ¬ s.Prime := by
          intro hsp
          have h2dvd : 2 ∣ s := ⟨k, by omega⟩
          have h2eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hsp).mp h2dvd
          omega
        have h1 := two_le_primeFactorsList_length_of_not_prime (by omega) hs_np
        have h2 := one_le_primeFactorsList_length (by omega : 2 ≤ s + 1)
        omega
      · have hs1_np : ¬ (s + 1).Prime := by
          intro hsp
          have h2dvd : 2 ∣ s + 1 := ⟨k + 1, by omega⟩
          have h2eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hsp).mp h2dvd
          omega
        have h1 := one_le_primeFactorsList_length (by omega : 2 ≤ s)
        have h2 := two_le_primeFactorsList_length_of_not_prime (by omega) hs1_np
        omega
    omega
  have hE_le : E.card ≤ if (s + 1).Prime then 1 else 0 := by
    split_ifs with hsp
    · have hsub : E ⊆ {(s + 1) ^ 2} := by
        intro m hm
        rw [Finset.mem_singleton]
        by_contra hne2
        have hne1 : m ≠ s * (s + 1) := by
          intro heq
          exact hnot_prod (heq ▸ hm)
        rw [Finset.mem_filter] at hm
        exact hm.2 (three_le_primeFactorsList_length_of_mem_smooth hm.1 hne1 hne2)
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hs2 : 2 ≤ s := Nat.le_sqrt.mpr (by omega)
      have hnot_sq : (s + 1) ^ 2 ∉ E := by
        intro hmem
        rw [Finset.mem_filter] at hmem
        have hperm : ((s + 1) * (s + 1)).primeFactorsList.Perm
            ((s + 1).primeFactorsList ++ (s + 1).primeFactorsList) :=
          Nat.perm_primeFactorsList_mul (by omega) (by omega)
        have hlen_eq : ((s + 1) ^ 2).primeFactorsList.length =
            (s + 1).primeFactorsList.length + (s + 1).primeFactorsList.length := by
          rw [sq]
          simpa [List.length_append] using hperm.length_eq
        have h2 := two_le_primeFactorsList_length_of_not_prime (by omega : 2 ≤ s + 1) hsp
        omega
      have hsub : E ⊆ ∅ := by
        intro m hm
        have hne1 : m ≠ s * (s + 1) := fun heq ↦ hnot_prod (heq ▸ hm)
        have hne2 : m ≠ (s + 1) ^ 2 := fun heq ↦ hnot_sq (heq ▸ hm)
        rw [Finset.mem_filter] at hm
        exact absurd (three_le_primeFactorsList_length_of_mem_smooth hm.1 hne1 hne2) hm.2
      have hzero : E.card ≤ 0 := (Finset.card_le_card hsub).trans (by simp)
      omega
  omega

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

/-- **T71.3 (All-`n` Zero-Exception Upper-Octave Smooth + Cofactor Merge)**:
For every `n : ℕ`, the upper-octave smooth count (`(s + 1) / 2 < maxSmoothDiv n m`) plus the
upper-octave semiprime cofactor count (`(s + 1) / 2 < d ≤ s + 1`) is bounded unconditionally by
the plain divisor-multiplicity sum `∑ d ∈ Ioc ((s + 1) / 2) (s + 1), (U_n / d - p_n / d)`. -/
theorem upper_octave_smooth_add_cofactor_le (n : ℕ) :
    ((andricaSmoothSet n).filter
        (fun m ↦ (Nat.sqrt (nthPrime n) + 1) / 2 < maxSmoothDiv n m)).card +
      (∑ d ∈ Finset.Ioc ((Nat.sqrt (nthPrime n) + 1) / 2) (Nat.sqrt (nthPrime n) + 1),
        (Nat.primeCounting (counterexampleUpper n / d) -
          Nat.primeCounting (max (Nat.sqrt (nthPrime n) + 1) (nthPrime n / d)))) ≤
      ∑ d ∈ Finset.Ioc ((Nat.sqrt (nthPrime n) + 1) / 2) (Nat.sqrt (nthPrime n) + 1),
        (counterexampleUpper n / d - nthPrime n / d) := by
  classical
  set p := nthPrime n
  set s := Nat.sqrt p
  set U := counterexampleUpper n
  set I := counterexampleInterval n
  set B : Finset ℕ := Finset.Ioc ((s + 1) / 2) (s + 1)
  set S_high : Finset ℕ := (andricaSmoothSet n).filter (fun m ↦ (s + 1) / 2 < maxSmoothDiv n m)
  set C : Finset (Σ _d : ℕ, ℕ) :=
    B.sigma (fun d ↦ (Finset.Ioc (max (s + 1) (p / d)) (U / d)).filter Nat.Prime)
  set T : Finset (Σ _d : ℕ, ℕ) :=
    B.sigma (fun d ↦ I.filter (fun m ↦ d ∣ m))
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hhalf : 1 ≤ (s + 1) / 2 := Nat.div_pos (by omega) (by omega)
  have hC_card : C.card =
      ∑ d ∈ B, (Nat.primeCounting (U / d) - Nat.primeCounting (max (s + 1) (p / d))) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    exact card_filter_prime_Ioc _ _
  have hT_card : T.card = ∑ d ∈ B, (U / d - p / d) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_pos : 0 < d := by
      rw [Finset.mem_Ioc] at hd
      omega
    symm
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
      rcases hmI' with ⟨hpm, hmU⟩
      refine ⟨m / d, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hdvd⟩
      · refine (Nat.div_lt_iff_lt_mul hd_pos).mpr ?_
        rw [mul_comm, Nat.mul_div_cancel' hdvd]
        exact hpm
      · refine (Nat.le_div_iff_mul_le hd_pos).mpr ?_
        rw [mul_comm, Nat.mul_div_cancel' hdvd]
        exact hmU
  let f : ℕ → (Σ _d : ℕ, ℕ) := fun m ↦ ⟨maxSmoothDiv n m, m⟩
  let g : (Σ _d : ℕ, ℕ) → (Σ _d : ℕ, ℕ) := fun x ↦ ⟨x.1, x.1 * x.2⟩
  have hf_sub : S_high.image f ⊆ T := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
    rw [Finset.mem_filter] at hm
    rcases hm with ⟨hm_smooth, hm_gt⟩
    have hmI : m ∈ I := (Finset.mem_filter.mp hm_smooth).1
    have hmI' := Finset.mem_Ioc.mp hmI
    have hm0 : m ≠ 0 := by omega
    obtain ⟨hd_dvd, _, hd_le, _⟩ := maxSmoothDiv_dvd_and_le (n := n) hm0
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_Ioc.mpr ⟨hm_gt, hd_le⟩, Finset.mem_filter.mpr ⟨hmI, hd_dvd⟩⟩
  have hg_sub : C.image g ⊆ T := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simp only [C, B, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioc] at hx
    rcases hx with ⟨⟨hd_gt, hd_le⟩, ⟨hmax, hqU⟩, _⟩
    have hd_pos : 0 < x.1 := by omega
    have hpd : p / x.1 < x.2 := lt_of_le_of_lt (le_max_right _ _) hmax
    have hpm : p < x.1 * x.2 := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hd_pos).mp hpd
    have hmU : x.1 * x.2 ≤ U := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd_pos).mp hqU
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_Ioc.mpr ⟨hd_gt, hd_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpm, hmU⟩, dvd_mul_right x.1 x.2⟩⟩
  have hf_inj : Set.InjOn f S_high := by
    intro m₁ _ m₂ _ heq
    exact congr_arg (fun z : Σ _ : ℕ, ℕ ↦ z.2) heq
  have hg_inj : Set.InjOn g C := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx1_mem : x₁.1 ∈ B := (Finset.mem_sigma.mp hx₁).1
    have hx1_pos : 0 < x₁.1 := by
      rw [Finset.mem_Ioc] at hx1_mem
      omega
    have h1 : x₁.1 = x₂.1 := by
      have h' : (g x₁).1 = (g x₂).1 := congr_arg Sigma.fst heq
      simpa [g] using h'
    have hmul : x₁.1 * x₁.2 = x₂.1 * x₂.2 := by
      have h' : (g x₁).2 = (g x₂).2 := congr_arg (fun z : Σ _ : ℕ, ℕ ↦ z.2) heq
      simpa [g] using h'
    rw [← h1] at hmul
    have h2 : x₁.2 = x₂.2 := Nat.mul_left_cancel hx1_pos hmul
    exact Sigma.ext h1 (heq_of_eq h2)
  have hdisj : Disjoint (S_high.image f) (C.image g) := by
    rw [Finset.disjoint_left]
    intro y hyf hyg
    rcases Finset.mem_image.mp hyf with ⟨m, hm, rfl⟩
    rcases Finset.mem_image.mp hyg with ⟨x, hx, hgx⟩
    have hm_eq : x.1 * x.2 = m := congr_arg (fun z : Σ _ : ℕ, ℕ ↦ z.2) hgx
    have hm_smooth : m ∈ andricaSmoothSet n := (Finset.mem_filter.mp hm).1
    have hsmooth := (Finset.mem_filter.mp hm_smooth).2
    simp only [C, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioc] at hx
    rcases hx with ⟨_, ⟨hmax, _⟩, hqP⟩
    have hsq : s + 1 < x.2 := lt_of_le_of_lt (le_max_left _ _) hmax
    have hqm : x.2 ∣ m := hm_eq ▸ dvd_mul_left x.2 x.1
    have hq_le : x.2 ≤ s + 1 := hsmooth x.2 hqP hqm
    omega
  have hunion_sub : S_high.image f ∪ C.image g ⊆ T := Finset.union_subset hf_sub hg_sub
  have hle : (S_high.image f ∪ C.image g).card ≤ T.card := Finset.card_le_card hunion_sub
  rw [Finset.card_union_eq_card_add_card.mpr hdisj,
    Finset.card_image_of_injOn hf_inj, Finset.card_image_of_injOn hg_inj,
    hC_card, hT_card] at hle
  exact hle

end Andrica
