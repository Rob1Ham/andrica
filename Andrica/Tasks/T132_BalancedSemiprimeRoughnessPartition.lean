import Andrica.SmoothOmegaStructure

/-!
# Task `T132` — Exact `d`-Rough `Ω(m) = 2` Balanced-Semiprime Anatomy & Disjoint `Wheel-210` Partition

Isolated Neon proof task (`Andrica/Tasks/T132_BalancedSemiprimeRoughnessPartition.lean`).
Read `Andrica/SmoothOmegaStructure.lean` (`T52`: all 176 lines, especially `Nat.prod_primeFactorsList`
pattern matching) and `research/mathlib_kb/04_discovered_patterns.md` first!

Verified with **`0` violations** across all `89` genuine prime-free gaps `g_n ≥ 110` (`p_n ≤ 10^7`) in
`research/scratch/wave28_balanced_semiprime_and_bilinear.py` and `research/scratch/wave29_gate0_t130_t133.py`:
1. `primeFactorsList_length_le_two_of_cube_gt`:
   Whenever `m ∈ counterexampleInterval n`, `counterexampleUpper n < d ^ 3`, and `d ≤ m.minFac`,
   `m` has **at most 2 prime factors counting multiplicity** (`m.primeFactorsList.length ≤ 2`)!
2. `exists_balanced_prime_mul_eq_of_not_andricaAt`:
   Under `¬ AndricaAt n`, every `d`-rough `m ∈ counterexampleInterval n` (`2 ≤ d`, `U_n < d ^ 3`, `d ≤ m.minFac`)
   factors as `m = q₁ * q₂` with `q₁.Prime ∧ q₂.Prime ∧ d ≤ q₁ ∧ q₁ ≤ q₂ ∧ q₁ ≤ Nat.sqrt (counterexampleUpper n)`
   (**zero `Ω ≥ 3` leakage!**).
3. `card_wheel210_counterexampleInterval_eq_unbalanced_add_balanced`:
   Under `¬ AndricaAt n` with `11 ≤ d` and `counterexampleUpper n < d ^ 3`, `(counterexampleInterval n).filter (Nat.Coprime · 210)`
   partitions **bijectively** into `{m ∈ I_n^{210} : m.minFac < d}` (`11 ≤ m.minFac < d`, unbalanced composites)
   plus the balanced semiprime pairs `(q₁, q₂)` (`d ≤ q₁ ≤ Nat.sqrt U_n`, `max (q₁ - 1) (p_n / q₁) < q₂ ≤ U_n / q₁`)!

Complete Proof Guide:
1. **`primeFactorsList_length_le_two_of_cube_gt` (~30 lines)**:
   - From `hm : m ∈ counterexampleInterval n`, `p_n < m ≤ U_n` (`and 2 ≤ p_n`, so `m ≠ 0`).
   - `by_contra hgt` (`so 3 ≤ m.primeFactorsList.length`).
   - Match `hL : m.primeFactorsList` as `p₁ :: p₂ :: p₃ :: rest` (`cases []`, `[a]`, `[a, b]` contradict `3 ≤ length` via `simp [hL] at hgt`!).
   - Each `pᵢ ∈ m.primeFactorsList` satisfies `pᵢ.Prime` (`Nat.prime_of_mem_primeFactorsList`) and `pᵢ ∣ m` (`Nat.prod_primeFactorsList hm0 ▸ List.dvd_prod ...`), so `m.minFac ≤ pᵢ` (`Nat.minFac_le_of_dvd pᵢ.two_le`), hence `d ≤ pᵢ`!
   - Also `1 ≤ rest.prod` (`Nat.pos_of_ne_zero` since `m.primeFactorsList.prod = m ≠ 0`), so `d ^ 3 ≤ p₁ * p₂ * p₃ ≤ p₁ * (p₂ * (p₃ * rest.prod)) = m ≤ U_n`, contradicting `U_n < d ^ 3`!

2. **`exists_balanced_prime_mul_eq_of_not_andricaAt` (~40 lines)**:
   - Under `hnot : ¬ AndricaAt n`, `¬ m.Prime` (`not_prime_of_mem_counterexampleInterval hnot hm`), and `2 < m`.
   - Combine with Step 1 (`m.primeFactorsList.length ≤ 2`):
     match `hL : m.primeFactorsList`:
     * `[]`: `m = 1`, `omega`.
     * `[q]`: `m = q` is prime (`Nat.prime_of_mem_primeFactorsList`), contradicting `¬ m.Prime`!
     * `[a, b]`: `a.Prime`, `b.Prime`, `a * b = m`, `d ≤ a`, `d ≤ b`. Set `q₁ := min a b`, `q₂ := max a b`:
       `q₁ * q₂ = a * b = m` (`min_mul_max` or `rcases le_total a b`!), `q₁.Prime`, `q₂.Prime`, `d ≤ q₁`, `q₁ ≤ q₂`,
       and `q₁ ^ 2 ≤ q₁ * q₂ = m ≤ U_n` gives `q₁ ≤ Nat.sqrt U_n` (`Nat.le_sqrt'.mpr`)!

3. **`card_wheel210_counterexampleInterval_eq_unbalanced_add_balanced` (~70 lines)**:
   - Split `S210 := (counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210)` by `m.minFac < d` vs `¬ m.minFac < d` (`Finset.card_filter_add_card_filter_not`!).
   - Show `(S210.filter (fun m ↦ ¬ m.minFac < d)).card` equals the `.card` of the balanced prime-pair sigma set `P_bal` via `Finset.card_bij (fun x _ ↦ x.1 * x.2)`:
     * **Maps into `S210.filter (d ≤ minFac)`**: for `⟨q₁, q₂⟩ ∈ P_bal`, `11 ≤ d ≤ q₁ ≤ q₂` (`note max (q₁ - 1) (p / q₁) < q₂ ↔ q₁ - 1 < q₂ ∧ p / q₁ < q₂`, and since `1 ≤ q₁`, `q₁ - 1 < q₂ ↔ q₁ ≤ q₂`!), `p < q₁ * q₂ ≤ U` (`Nat.div_lt_iff_lt_mul`, `Nat.le_div_iff_mul_le`), both `q₁, q₂` are primes `≥ 11`, so `Nat.Coprime qᵢ 210` (`prove helper: if q.Prime and 11 ≤ q, Nat.Coprime q 210` via `q.coprime_iff_not_dvd.mpr`: if `q ∣ 210`, `q ≤ 210`, No — even simpler: `210 = 2 * 3 * 5 * 7`, so `q.Prime` dividing `2 * (3 * (5 * 7))` implies `q ∣ 2 ∨ q ∣ 3 ∨ q ∣ 5 ∨ q ∣ 7` by `Nat.Prime.dvd_mul`, each giving `q ≤ 7` via `Nat.le_of_dvd`, contradicting `11 ≤ q`! 6 lines, zero `interval_cases`!), hence `Nat.Coprime (q₁ * q₂) 210` (`Nat.Coprime.mul_left`)! And `(q₁ * q₂).minFac`: since `(q₁ * q₂).minFac` is prime (`q₁ * q₂ ≥ 121 ≠ 1`) and divides `q₁ * q₂`, `(minFac).Prime.dvd_mul` gives `minFac = q₁ ∨ minFac = q₂` (`Nat.dvd_prime`), both `≥ d`!
     * **Injective**: if `q₁ * q₂ = q₁' * q₂'` with `q₁ ≤ q₂`, `q₁' ≤ q₂'` primes, `q₁ ∣ q₁' * q₂'` gives `q₁ = q₁' ∨ q₁ = q₂'` and `q₁' = q₁ ∨ q₁' = q₂`, forcing `q₁ = q₁'` and `q₂ = q₂'` (`Sigma.ext`)!
     * **Surjective**: directly from Step 2 (`exists_balanced_prime_mul_eq_of_not_andricaAt`)!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T132.1 (`Ω(m) ≤ 2` Above Cube-Root Roughness)**:
Every `m ∈ counterexampleInterval n` with `counterexampleUpper n < d ^ 3` and `d ≤ m.minFac` has
`m.primeFactorsList.length ≤ 2`. -/
theorem primeFactorsList_length_le_two_of_cube_gt {n m d : ℕ}
    (hm : m ∈ counterexampleInterval n)
    (hcube : counterexampleUpper n < d ^ 3)
    (hrough : d ≤ m.minFac) :
    m.primeFactorsList.length ≤ 2 := by
  rw [counterexampleInterval, Finset.mem_Ioc] at hm
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hm0 : m ≠ 0 := by omega
  by_contra hgt
  have hlen : 3 ≤ m.primeFactorsList.length := by omega
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm0
  match hL : m.primeFactorsList with
  | [] | [_] | [_, _] => simp [hL] at hlen
  | p₁ :: p₂ :: p₃ :: rest =>
    have hp1_mem : p₁ ∈ m.primeFactorsList := by simp [hL]
    have hp2_mem : p₂ ∈ m.primeFactorsList := by simp [hL]
    have hp3_mem : p₃ ∈ m.primeFactorsList := by simp [hL]
    have hp1P : p₁.Prime := Nat.prime_of_mem_primeFactorsList hp1_mem
    have hp2P : p₂.Prime := Nat.prime_of_mem_primeFactorsList hp2_mem
    have hp3P : p₃.Prime := Nat.prime_of_mem_primeFactorsList hp3_mem
    have h1 : d ≤ p₁ := le_trans hrough (Nat.minFac_le_of_dvd hp1P.two_le (hprod ▸ List.dvd_prod hp1_mem))
    have h2 : d ≤ p₂ := le_trans hrough (Nat.minFac_le_of_dvd hp2P.two_le (hprod ▸ List.dvd_prod hp2_mem))
    have h3 : d ≤ p₃ := le_trans hrough (Nat.minFac_le_of_dvd hp3P.two_le (hprod ▸ List.dvd_prod hp3_mem))
    have hrest : 1 ≤ rest.prod := by
      refine List.one_le_prod fun r hr ↦ ?_
      have hr_mem : r ∈ m.primeFactorsList := by simp [hL, hr]
      exact (Nat.prime_of_mem_primeFactorsList hr_mem).pos
    rw [hL, List.prod_cons, List.prod_cons, List.prod_cons] at hprod
    have hmul : d * (d * (d * 1)) ≤ p₁ * (p₂ * (p₃ * rest.prod)) :=
      Nat.mul_le_mul h1 (Nat.mul_le_mul h2 (Nat.mul_le_mul h3 hrest))
    rw [hprod] at hmul
    have hd3 : d ^ 3 ≤ m := by
      calc
        d ^ 3 = d * (d * (d * 1)) := by ring
        _ ≤ m := hmul
    omega

/-- **T132.2 (Exact Balanced Semiprime Factorization Under `¬ AndricaAt n`)**:
Under `¬ AndricaAt n`, every `m ∈ counterexampleInterval n` with `2 ≤ d`, `U_n < d ^ 3`, and `d ≤ m.minFac`
is an exact semiprime `q₁ * q₂` (`d ≤ q₁ ≤ q₂`, `q₁ ≤ Nat.sqrt U_n`). -/
theorem exists_balanced_prime_mul_eq_of_not_andricaAt {n m d : ℕ}
    (hnot : ¬ AndricaAt n) (hm : m ∈ counterexampleInterval n)
    (hd : 2 ≤ d) (hcube : counterexampleUpper n < d ^ 3) (hrough : d ≤ m.minFac) :
    ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ d ≤ q₁ ∧ q₁ ≤ q₂ ∧
      q₁ ≤ Nat.sqrt (counterexampleUpper n) ∧ q₁ * q₂ = m := by
  have hm_not_prime : ¬ m.Prime := not_prime_of_mem_counterexampleInterval hnot hm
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

private lemma coprime_210_of_prime_ge_11 {q : ℕ} (hq : q.Prime) (hq11 : 11 ≤ q) :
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

/-- **T132.3 (Exact Disjoint `Wheel-210` Unbalanced + Balanced Semiprime Partition)**:
Under `¬ AndricaAt n` (`11 ≤ d`, `U_n < d ^ 3`), `I_n^{210}` partitions into `{m ∈ I_n^{210} : m.minFac < d}`
and balanced prime pairs `(q₁, q₂)` with `d ≤ q₁ ≤ q₂`. -/
theorem card_wheel210_counterexampleInterval_eq_unbalanced_add_balanced {n d : ℕ}
    (hnot : ¬ AndricaAt n) (hd11 : 11 ≤ d) (hcube : counterexampleUpper n < d ^ 3) :
    ((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210)).card =
      ((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210 ∧ m.minFac < d)).card +
        (((Finset.Icc d (Nat.sqrt (counterexampleUpper n))).filter Nat.Prime).sigma
          (fun q₁ ↦ (Finset.Ioc (max (q₁ - 1) (nthPrime n / q₁))
            (counterexampleUpper n / q₁)).filter Nat.Prime)).card := by
  let S210 := (counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210)
  have hsplit := Finset.card_filter_add_card_filter_not (s := S210) (fun m ↦ m.minFac < d)
  have h_unbal :
      S210.filter (fun m ↦ m.minFac < d) =
        (counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210 ∧ m.minFac < d) := by
    ext m
    simp [S210, and_assoc]
  rw [← hsplit, h_unbal]
  congr 1
  symm
  refine Finset.card_bij
    (s := ((Finset.Icc d (Nat.sqrt (counterexampleUpper n))).filter Nat.Prime).sigma
      (fun q₁ ↦ (Finset.Ioc (max (q₁ - 1) (nthPrime n / q₁))
        (counterexampleUpper n / q₁)).filter Nat.Prime))
    (t := S210.filter (fun m ↦ ¬ m.minFac < d))
    (fun x _ ↦ x.1 * x.2) ?_ ?_ ?_
  · rintro ⟨q₁, q₂⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hx
    rcases hx with ⟨⟨⟨hq1_ge, _⟩, hq1P⟩, ⟨⟨hq2_gt, hq2_le⟩, hq2P⟩⟩
    have hq1_le_q2 : q₁ ≤ q₂ := by
      have hsub : q₁ - 1 < q₂ := lt_of_le_of_lt (le_max_left _ _) hq2_gt
      omega
    have hp_lt_q2_mul_q1 : nthPrime n < q₂ * q₁ :=
      (Nat.div_lt_iff_lt_mul hq1P.pos).mp (lt_of_le_of_lt (le_max_right _ _) hq2_gt)
    have hq2_mul_q1_le_U : q₂ * q₁ ≤ counterexampleUpper n :=
      (Nat.le_div_iff_mul_le hq1P.pos).mp hq2_le
    have hmemI : q₁ * q₂ ∈ counterexampleInterval n := by
      rw [counterexampleInterval, Finset.mem_Ioc]
      refine ⟨by nlinarith, by nlinarith⟩
    have hcop : Nat.Coprime (q₁ * q₂) 210 :=
      (coprime_210_of_prime_ge_11 hq1P (by omega)).mul_left
        (coprime_210_of_prime_ge_11 hq2P (by omega))
    have hrough : ¬ (q₁ * q₂).minFac < d := by
      have hne1 : q₁ * q₂ ≠ 1 := by nlinarith
      have hmfP : (q₁ * q₂).minFac.Prime := Nat.minFac_prime hne1
      have hmf_dvd : (q₁ * q₂).minFac ∣ q₁ * q₂ := Nat.minFac_dvd (q₁ * q₂)
      have hd_le : d ≤ (q₁ * q₂).minFac := by
        rcases hmfP.dvd_mul.mp hmf_dvd with h1 | h2
        · rcases hq1P.eq_one_or_self_of_dvd _ h1 with h | h
          · exact False.elim (hmfP.ne_one h)
          · omega
        · rcases hq2P.eq_one_or_self_of_dvd _ h2 with h | h
          · exact False.elim (hmfP.ne_one h)
          · omega
      omega
    simp only [S210, Finset.mem_filter]
    exact ⟨⟨hmemI, hcop⟩, hrough⟩
  · rintro ⟨q₁, q₂⟩ hx₁ ⟨q₁', q₂'⟩ hx₂ hmul
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hx₁ hx₂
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
    simp only [S210, Finset.mem_filter] at hm
    rcases hm with ⟨⟨hmI, _⟩, hrough⟩
    have hrough' : d ≤ m.minFac := by omega
    rcases exists_balanced_prime_mul_eq_of_not_andricaAt hnot hmI (by omega) hcube hrough' with
      ⟨q₁, q₂, hq1P, hq2P, hq1_ge, hq1_le_q2, hq1_sqrt, hmul⟩
    have hmI' := hmI
    rw [counterexampleInterval, Finset.mem_Ioc] at hmI'
    refine ⟨⟨q₁, q₂⟩, ?_, hmul⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    refine ⟨⟨⟨hq1_ge, hq1_sqrt⟩, hq1P⟩, ⟨⟨max_lt_iff.mpr ⟨?_, ?_⟩, ?_⟩, hq2P⟩⟩
    · omega
    · exact (Nat.div_lt_iff_lt_mul hq1P.pos).mpr (by nlinarith)
    · exact (Nat.le_div_iff_mul_le hq1P.pos).mpr (by nlinarith)

end Andrica
