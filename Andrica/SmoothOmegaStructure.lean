import Andrica.ExactBuchstabEquiv
import Mathlib.Data.Nat.Factors

/-!
# Task `T52` — Three-Prime-Factor (`Ω(m) ≥ 3`) & Cube-Root `minFac` Anatomy of `andricaSmoothSet n`

Isolated Neon proof task (`Andrica/Tasks/T52_SmoothOmegaStructure.lean`).
Read `research/mathlib_kb/16_wave13_zero_sum_explicit_smooth.md` and `Andrica/ExactBuchstabEquiv.lean` first!

Establishes for **every `n : ℕ`** (`n = 0, 1, 2, ...`, zero cutoff):
1. `three_le_primeFactorsList_length_of_mem_smooth`: Every `m ∈ andricaSmoothSet n` outside the at-most-two
   exceptional points `{s * (s + 1), (s + 1) ^ 2}` (`s = Nat.sqrt (nthPrime n)`) has **at least 3 prime
   factors counting multiplicity** (`3 ≤ m.primeFactorsList.length`, i.e., `Ω(m) ≥ 3`)!
2. `minFac_pow_three_le_of_mem_smooth`: Every `m ∈ andricaSmoothSet n` outside `{s * (s + 1), (s + 1) ^ 2}`
   satisfies `m.minFac ^ 3 ≤ m` (hence `m.minFac ^ 3 ≤ counterexampleUpper n`, dropping `minFac` from
   `√p_n` all the way down to `U_n^(1/3) ≈ p_n^(1/3)`!).
3. `card_andricaSmoothSet_le_two_add_triple`: `(andricaSmoothSet n).card ≤ 2 + ((andricaSmoothSet n).filter (fun m ↦ 3 ≤ m.primeFactorsList.length)).card`.
4. `andricaAt_of_triple_smooth_add_cofactor_lt` (**Endgame Gateway 3G**): Combines `T52.3` with
   `andricaAt_iff_smooth_add_cofactor_lt_andricaSpan` (`ExactBuchstabEquiv.lean`).

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T52.1 (Triple Prime-Factor Lower Bound on `andricaSmoothSet n`)**:
For every `n : ℕ` and `m ∈ andricaSmoothSet n`, if `m ≠ s * (s + 1)` and `m ≠ (s + 1) ^ 2`
(`s = Nat.sqrt (nthPrime n)`), then `3 ≤ m.primeFactorsList.length` (`Ω(m) ≥ 3`). -/
theorem three_le_primeFactorsList_length_of_mem_smooth {n m : ℕ}
    (hm : m ∈ andricaSmoothSet n)
    (hne1 : m ≠ Nat.sqrt (nthPrime n) * (Nat.sqrt (nthPrime n) + 1))
    (hne2 : m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2) :
    3 ≤ m.primeFactorsList.length := by
  classical
  set p := nthPrime n
  set s := Nat.sqrt p
  rw [andricaSmoothSet, Finset.mem_filter, counterexampleInterval, Finset.mem_Ioc] at hm
  rcases hm with ⟨⟨hpm, _⟩, hsmooth⟩
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hm0 : m ≠ 0 := by omega
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hsq_le : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hs_succ_le : s + 1 ≤ p := by
    rcases le_or_gt s 1 with hs_le1 | hs_ge2
    · omega
    · nlinarith
  by_contra hlt
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm0
  match hL : m.primeFactorsList with
  | [] =>
    rw [hL, List.prod_nil] at hprod
    omega
  | [q] =>
    have hq_mem : q ∈ m.primeFactorsList := by simp [hL]
    have hqP : q.Prime := Nat.prime_of_mem_primeFactorsList hq_mem
    have hqm : q ∣ m := hprod ▸ List.dvd_prod hq_mem
    have hq_le : q ≤ s + 1 := hsmooth q hqP hqm
    rw [hL, List.prod_singleton] at hprod
    omega
  | [q₁, q₂] =>
    have hq1_mem : q₁ ∈ m.primeFactorsList := by simp [hL]
    have hq2_mem : q₂ ∈ m.primeFactorsList := by simp [hL]
    have hq1P : q₁.Prime := Nat.prime_of_mem_primeFactorsList hq1_mem
    have hq2P : q₂.Prime := Nat.prime_of_mem_primeFactorsList hq2_mem
    have hq1m : q₁ ∣ m := hprod ▸ List.dvd_prod hq1_mem
    have hq2m : q₂ ∣ m := hprod ▸ List.dvd_prod hq2_mem
    have hq1_le : q₁ ≤ s + 1 := hsmooth q₁ hq1P hq1m
    have hq2_le : q₂ ≤ s + 1 := hsmooth q₂ hq2P hq2m
    have hmul : q₁ * q₂ = m := by
      rw [hL] at hprod
      simpa using hprod
    have hq1_ge : s ≤ q₁ := by
      by_contra hlt1
      have h1 : q₁ + 1 ≤ s := by omega
      rcases le_or_gt q₂ s with hq2s | hq2s
      · have hq2_pos : 0 < q₂ := hq2P.pos
        nlinarith
      · have h2 : q₂ = s + 1 := by omega
        nlinarith
    have hq2_ge : s ≤ q₂ := by
      by_contra hlt2
      have h2 : q₂ + 1 ≤ s := by omega
      rcases le_or_gt q₁ s with hq1s | hq1s
      · have hq1_pos : 0 < q₁ := hq1P.pos
        nlinarith
      · have h1 : q₁ = s + 1 := by omega
        nlinarith
    rcases Nat.eq_or_lt_of_le hq1_ge with hq1s | hq1gt <;>
      rcases Nat.eq_or_lt_of_le hq2_ge with hq2s | hq2gt
    · nlinarith
    · have hq2s1 : q₂ = s + 1 := by omega
      exact hne1 (by rw [← hmul, ← hq1s, hq2s1])
    · have hq1s1 : q₁ = s + 1 := by omega
      exact hne1 (by rw [← hmul, hq1s1, ← hq2s, mul_comm])
    · have hq1s1 : q₁ = s + 1 := by omega
      have hq2s1 : q₂ = s + 1 := by omega
      exact hne2 (by rw [← hmul, hq1s1, hq2s1, sq])
  | _ :: _ :: _ :: _ =>
    simp [hL] at hlt

/-- **T52.2 (Cube-Root `minFac` Bound on `andricaSmoothSet n`)**:
Every `m ∈ andricaSmoothSet n` outside `{s * (s + 1), (s + 1) ^ 2}` satisfies
`m.minFac ^ 3 ≤ m` and `m.minFac ^ 3 ≤ counterexampleUpper n`. -/
theorem minFac_pow_three_le_of_mem_smooth {n m : ℕ}
    (hm : m ∈ andricaSmoothSet n)
    (hne1 : m ≠ Nat.sqrt (nthPrime n) * (Nat.sqrt (nthPrime n) + 1))
    (hne2 : m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2) :
    m.minFac ^ 3 ≤ m ∧ m.minFac ^ 3 ≤ counterexampleUpper n := by
  classical
  have hlen : 3 ≤ m.primeFactorsList.length :=
    three_le_primeFactorsList_length_of_mem_smooth hm hne1 hne2
  have hmI := hm
  rw [andricaSmoothSet, Finset.mem_filter, counterexampleInterval, Finset.mem_Ioc] at hmI
  have hm0 : m ≠ 0 := by omega
  have hmU : m ≤ counterexampleUpper n := hmI.1.2
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm0
  have hpow : m.minFac ^ 3 ≤ m := by
    match hL : m.primeFactorsList with
    | [] | [_] | [_, _] => simp [hL] at hlen
    | q₁ :: q₂ :: q₃ :: rest =>
      have hq1_mem : q₁ ∈ m.primeFactorsList := by simp [hL]
      have hq2_mem : q₂ ∈ m.primeFactorsList := by simp [hL]
      have hq3_mem : q₃ ∈ m.primeFactorsList := by simp [hL]
      have hq1P : q₁.Prime := Nat.prime_of_mem_primeFactorsList hq1_mem
      have hq2P : q₂.Prime := Nat.prime_of_mem_primeFactorsList hq2_mem
      have hq3P : q₃.Prime := Nat.prime_of_mem_primeFactorsList hq3_mem
      have h1 : m.minFac ≤ q₁ := Nat.minFac_le_of_dvd hq1P.two_le (hprod ▸ List.dvd_prod hq1_mem)
      have h2 : m.minFac ≤ q₂ := Nat.minFac_le_of_dvd hq2P.two_le (hprod ▸ List.dvd_prod hq2_mem)
      have h3 : m.minFac ≤ q₃ := Nat.minFac_le_of_dvd hq3P.two_le (hprod ▸ List.dvd_prod hq3_mem)
      have hrest : 1 ≤ rest.prod := by
        refine List.one_le_prod fun r hr ↦ ?_
        have hr_mem : r ∈ m.primeFactorsList := by simp [hL, hr]
        exact (Nat.prime_of_mem_primeFactorsList hr_mem).pos
      rw [hL, List.prod_cons, List.prod_cons, List.prod_cons] at hprod
      have hle_mul : m.minFac * (m.minFac * (m.minFac * 1)) ≤ q₁ * (q₂ * (q₃ * rest.prod)) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul h2 (Nat.mul_le_mul h3 hrest))
      rw [hprod] at hle_mul
      simpa [pow_succ, mul_assoc] using hle_mul
  exact ⟨hpow, le_trans hpow hmU⟩

/-- **T52.3**: At most two elements of `andricaSmoothSet n` can have fewer than 3 prime factors
(counting multiplicity). -/
theorem card_andricaSmoothSet_le_two_add_triple (n : ℕ) :
    (andricaSmoothSet n).card ≤
      2 + ((andricaSmoothSet n).filter (fun m ↦ 3 ≤ m.primeFactorsList.length)).card := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := andricaSmoothSet n) (fun m ↦ 3 ≤ m.primeFactorsList.length)
  set s := Nat.sqrt (nthPrime n)
  have hsub : (andricaSmoothSet n).filter (fun m ↦ ¬ 3 ≤ m.primeFactorsList.length) ⊆
      {s * (s + 1), (s + 1) ^ 2} := by
    intro m hm
    rw [Finset.mem_filter] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hneither
    push Not at hneither
    exact hm.2 (three_le_primeFactorsList_length_of_mem_smooth hm.1 hneither.1 hneither.2)
  have hle2 : ((andricaSmoothSet n).filter (fun m ↦ ¬ 3 ≤ m.primeFactorsList.length)).card ≤ 2 :=
    (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

/-- **T52.4 (Endgame Gateway 3G — Triple-Smooth + Semiprime Cofactor Deficit Implies `AndricaAt n`)**:
For every `n : ℕ`, if the `Ω ≥ 3` `(⌊√p_n⌋ + 1)`-smooth count plus `2` plus the semiprime cofactor
prime count is strictly less than `andricaSpan n`, then `AndricaAt n` holds! -/
theorem andricaAt_of_triple_smooth_add_cofactor_lt (n : ℕ)
    (hlt :
      2 + ((andricaSmoothSet n).filter (fun m ↦ 3 ≤ m.primeFactorsList.length)).card +
        (∑ d ∈ Finset.Icc 2 (Nat.sqrt (nthPrime n) + 1),
          (Nat.primeCounting (counterexampleUpper n / d) -
            Nat.primeCounting (max (Nat.sqrt (nthPrime n) + 1) (nthPrime n / d)))) <
        andricaSpan n) :
    AndricaAt n := by
  have hle := card_andricaSmoothSet_le_two_add_triple n
  exact (andricaAt_iff_smooth_add_cofactor_lt_andricaSpan n).mpr (by omega)

end Andrica
