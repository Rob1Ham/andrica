import Andrica.Counterexample
import Andrica.ExactBuchstabEquiv

/-!
# Task `T134` — Universal `q > ⌊√p_n⌋` Quotient Adjacency, `2×`-Sharpened Odd Divisor Injectivity & Semiprime `B_k^×` Free Independence

Isolated Neon proof task (`Andrica/Tasks/T134_OddDivisorSqrtInjectivityAndSemiprimeForest.lean`).
Read `Andrica/Counterexample.lean` (`lines 215–245`), `Andrica/HyperbolicBinomialEquiv.lean`
(`floor_two_mul_sqrt_eq_natSqrt_four_mul`), `Andrica/ExactBuchstabEquiv.lean` (`counterexampleUpper_lt_sqrt_add_two_sq`),
and `research/mathlib_kb/04_discovered_patterns.md` first!

Verified with **`0 / 664,573` violations** across all primes `17 ≤ p_n < 10^7` in
`research/scratch/wave30_shifted_square_and_divisor_graph.py` and `research/scratch/wave30_gate0_t134_t137.py`:
1. `quot_sub_le_one_of_gt_sqrt_mul_mem_counterexampleInterval`:
   For **every** `n : ℕ` and **any** integer `q > Nat.sqrt (nthPrime n)`, any two multiples
   `a * q, b * q ∈ counterexampleInterval n` satisfy `a ≤ b + 1 ∧ b ≤ a + 1`.
2. `eq_of_odd_dvd_gt_sqrt_mem_counterexampleInterval`:
   `2×` sharpening of `T31g` (`eq_of_dvd_mem_counterexampleInterval`): every integer `q > Nat.sqrt (nthPrime n)`
   divides **at most one odd element** of `counterexampleInterval n` (`∀ n : ℕ`).
3. `semiprime_large_factor_ne_of_mem_counterexampleInterval`:
   For all `17 ≤ nthPrime n`, distinct semiprimes `q₁ * q₂ ≠ q₁' * q₂'` (`q₁ ≤ q₂`, `q₁' ≤ q₂'` primes)
   in `counterexampleInterval n` never share `q₂` with either prime factor of `q₁' * q₂'` (`q₂ ≠ q₂' ∧ q₂ ≠ q₁'`).
4. `semiprime_multiset_prod_eq_iff_of_mem_counterexampleInterval`:
   For all `17 ≤ nthPrime n`, the semiprimes (`m.primeFactorsList.length = 2`) in `counterexampleInterval n`
   are **freely multiplicatively independent over `ℤ`**: for all `M₁ M₂ : Multiset ℕ` supported on semiprimes
   in `counterexampleInterval n`, `M₁.prod = M₂.prod ↔ M₁ = M₂` (`B_k^×` for all `k ≥ 1` simultaneously!).

Complete Proof Guide:
1. **`quot_sub_le_one_of_gt_sqrt_mul_mem_counterexampleInterval` (~20 lines)**:
   - Let `p := nthPrime n`, `s := Nat.sqrt p`. Note `s + 1 ≤ q` and `p < (s + 1) ^ 2` (`Nat.lt_succ_sqrt' p`).
   - Thus `4 * p < (2 * (s + 1)) ^ 2` (`by nlinarith`), so `Nat.sqrt (4 * p) < 2 * (s + 1)` (`Nat.sqrt_lt'.mpr`).
   - Using `counterexampleUpper_eq` + `floor_two_mul_sqrt_eq_natSqrt_four_mul`: `counterexampleUpper n = p + 1 + Nat.sqrt (4 * p)`.
   - Prove helper `aux (ha hb) : a ≤ b + 1`: `by_contra hlt` (`b + 2 ≤ a`), then `2 * q ≤ (a - b) * q = a * q - b * q ≤ Nat.sqrt (4 * p) < 2 * (s + 1) ≤ 2 * q` (`omega` / `nlinarith`)! Apply `aux` symmetrically.

2. **`eq_of_odd_dvd_gt_sqrt_mem_counterexampleInterval` (~15 lines)**:
   - Obtain `⟨a, rfl⟩ := dvd_iff_exists_eq_mul_left.mp hd₁` and `⟨b, rfl⟩ := dvd_iff_exists_eq_mul_left.mp hd₂`.
   - Apply Step 1 (`a ≤ b + 1 ∧ b ≤ a + 1`).
   - From `Nat.odd_mul.mp hodd₁` and `Nat.odd_mul.mp hodd₂`, obtain `⟨k₁, rfl⟩ : Odd a` and `⟨k₂, rfl⟩ : Odd b`; `omega` gives `k₁ = k₂`!

3. **`semiprime_large_factor_ne_of_mem_counterexampleInterval` (~55 lines)**:
   - Set `p := nthPrime n`, `s := Nat.sqrt p`. From `17 ≤ p`, `4 ≤ s` (`Nat.le_sqrt.mpr (by omega)`).
   - Note `s < q₂`: if `q₂ ≤ s`, then `q₁ * q₂ ≤ s * s ≤ p` (`Nat.sqrt_le' p`), contradicting `p < q₁ * q₂`. So `s + 1 ≤ q₂` (`5 ≤ q₂`), and `q₂ % 2 = 1` (`rcases hq₂.eq_two_or_odd with rfl | hodd`, `omega`).
   - Also prove `counterexampleUpper n < (s + 1) * (s + 3)`:
     `p ≤ s ^ 2 + 2 * s` (`from p < (s + 1) ^ 2`), `Nat.sqrt (4 * p) ≤ 2 * s + 1` (`from Nat.sqrt (4 * p) < 2 * (s + 1)`), so `U = p + 1 + Nat.sqrt (4 * p) ≤ s ^ 2 + 4 * s + 2 < (s + 1) * (s + 3)` (`by nlinarith`)!
   - **First goal (`q₂ ≠ q₂'`)**: `intro heq; subst heq`.
     By Step 1 (`since s < q₂`), `q₁ ≤ q₁' + 1 ∧ q₁' ≤ q₁ + 1`, and `q₁ ≠ q₁'` (`from hne`).
     Helper `two_three_of_adj_primes {x : ℕ} (hx : x.Prime) (hx1 : (x + 1).Prime) : x = 2` (`rcases hx.eq_two_or_odd`, `rcases hx1.eq_two_or_odd`, `omega`!).
     So `{q₁, q₁'} = {2, 3}`, giving `p < 2 * q₂` and `3 * q₂ ≤ p + 1 + Nat.sqrt (4 * p)`.
     Hence `q₂ ≤ Nat.sqrt (4 * p)` and `p + 1 ≤ 2 * Nat.sqrt (4 * p)`, so `(p + 1) ^ 2 ≤ 4 * (Nat.sqrt (4 * p)) ^ 2 ≤ 16 * p` (`Nat.sqrt_le'`), contradicting `17 ≤ p` (`by nlinarith`)!
   - **Second goal (`q₂ ≠ q₁'`)**: `intro heq; subst heq` (`so s + 1 ≤ q₂ ≤ q₂'`).
     * Case `q₂ = q₂'`: `subst q₂'`. Since `q₂ * q₂ ∈ I_n` and `U < (s + 2) ^ 2` (`counterexampleUpper_lt_sqrt_add_two_sq n`), `q₂ < s + 2`, so `q₂ = s + 1`. Then `q₁ * (s + 1) ∈ I_n` and `(s + 1) * (s + 1) ∈ I_n` with `q₁ ≤ s + 1` and `q₁ ≠ s + 1` (`from hne`), so Step 1 gives `q₁ = s`. Then `s.Prime` and `(s + 1).Prime` force `s = 2`, contradicting `4 ≤ s`!
     * Case `q₂ < q₂'`: both `q₂ ≥ 5` and `q₂' > 5` are odd primes (`% 2 = 1`), so `q₂ + 2 ≤ q₂'`. Thus `(s + 1) * (s + 3) ≤ q₂ * q₂' ≤ U`, contradicting `U < (s + 1) * (s + 3)`!

4. **`semiprime_multiset_prod_eq_iff_of_mem_counterexampleInterval` (~50 lines)**:
   - Helper 1: `semiprime_iff_factor {m : ℕ} (hm0 : m ≠ 0) (hlen : m.primeFactorsList.length = 2) : ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≤ q₂ ∧ q₁ * q₂ = m` (match `hL : m.primeFactorsList` as `[a, b]`, take `min a b, max a b`).
   - Helper 2: `prime_dvd_multiset_prod {q : ℕ} (hq : q.Prime) {M : Multiset ℕ} (hdvd : q ∣ M.prod) : ∃ m ∈ M, q ∣ m` (6-line `Multiset.induction_on M`: `hq.dvd_mul.mp`).
   - Induct on `M₁` (`Multiset.induction_on M₁` generalizing `M₂`):
     * `M₁ = 0`: if `M₂ ≠ 0`, pick `m ∈ M₂` (`Multiset.exists_mem_of_ne_zero`), `2 ≤ p < m` and `m ∣ M₂.prod = 1` (`Multiset.dvd_prod`), `omega`.
     * `m ::ₘ M₁'`: factor `m = q₁ * q₂` (`q₁ ≤ q₂` primes). `q₂ ∣ m ∣ M₂.prod` gives `m' ∈ M₂` with `q₂ ∣ m'`. Factor `m' = q₁' * q₂'` (`q₁' ≤ q₂'` primes); `hq₂.dvd_mul.mp` + `Nat.Prime.eq_one_or_self_of_dvd` gives `q₂ = q₁' ∨ q₂ = q₂'`. By Step 3 (`by_contra hne`), `m = m'`! Write `M₂ = m ::ₘ M₂'` (`Multiset.exists_cons_of_mem`), cancel `m > 0` (`Nat.mul_left_cancel`), and apply IH!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T134.1 (Universal `q > ⌊√p_n⌋` Quotient-Adjacency Theorem)**:
Any integer `q > Nat.sqrt (nthPrime n)` divides at most two elements of `counterexampleInterval n`,
and any two multiples `a * q, b * q ∈ counterexampleInterval n` satisfy `a ≤ b + 1 ∧ b ≤ a + 1`. -/
theorem quot_sub_le_one_of_gt_sqrt_mul_mem_counterexampleInterval {n q a b : ℕ}
    (hq : Nat.sqrt (nthPrime n) < q)
    (ha : a * q ∈ counterexampleInterval n)
    (hb : b * q ∈ counterexampleInterval n) :
    a ≤ b + 1 ∧ b ≤ a + 1 := by
  have haux : ∀ x y : ℕ, x * q ∈ counterexampleInterval n →
      y * q ∈ counterexampleInterval n → x ≤ y + 1 := by
    intro x y hx hy
    rw [counterexampleInterval, Finset.mem_Ioc, counterexampleUpper_eq,
      floor_two_mul_sqrt_eq_natSqrt_four_mul] at hx hy
    set p := nthPrime n
    set s := Nat.sqrt p
    have hp_lt : p < (s + 1) ^ 2 := Nat.lt_succ_sqrt' p
    have h4p_lt : 4 * p < (2 * (s + 1)) ^ 2 := by nlinarith
    have hsqrt4p_lt : Nat.sqrt (4 * p) < 2 * (s + 1) := Nat.sqrt_lt'.mpr h4p_lt
    by_contra hlt
    have hdiff_ge : 2 * q ≤ (x - y) * q := Nat.mul_le_mul_right q (by omega)
    have hmul_sub : (x - y) * q = x * q - y * q := Nat.sub_mul x y q
    have hsub_le : x * q - y * q ≤ Nat.sqrt (4 * p) := by omega
    have hsq_le : s + 1 ≤ q := hq
    omega
  exact ⟨haux a b ha hb, haux b a hb ha⟩

/-- **T134.2 (`2×`-Sharpened Odd Large-Divisor Injection Above `⌊√p_n⌋`)**:
Every integer `q > Nat.sqrt (nthPrime n)` divides at most one odd element of `counterexampleInterval n`. -/
theorem eq_of_odd_dvd_gt_sqrt_mem_counterexampleInterval {n m₁ m₂ q : ℕ}
    (hm₁ : m₁ ∈ counterexampleInterval n) (hm₂ : m₂ ∈ counterexampleInterval n)
    (hodd₁ : Odd m₁) (hodd₂ : Odd m₂)
    (hq : Nat.sqrt (nthPrime n) < q)
    (hd₁ : q ∣ m₁) (hd₂ : q ∣ m₂) :
    m₁ = m₂ := by
  obtain ⟨a, ha⟩ := dvd_iff_exists_eq_mul_left.mp hd₁
  obtain ⟨b, hb⟩ := dvd_iff_exists_eq_mul_left.mp hd₂
  subst ha hb
  have hadj := quot_sub_le_one_of_gt_sqrt_mul_mem_counterexampleInterval hq hm₁ hm₂
  obtain ⟨k₁, rfl⟩ := (Nat.odd_mul.mp hodd₁).1
  obtain ⟨k₂, rfl⟩ := (Nat.odd_mul.mp hodd₂).1
  have hk : k₁ = k₂ := by omega
  rw [hk]

private lemma two_three_of_adj_primes {x : ℕ} (hx : x.Prime) (hx1 : (x + 1).Prime) : x = 2 := by
  have hx2 : 2 ≤ x := hx.two_le
  rcases hx.eq_two_or_odd with rfl | hodd
  · rfl
  · rcases hx1.eq_two_or_odd with h2 | hodd1 <;> omega

/-- **T134.3 (Private Large-Prime Factor Rigidity on Semiprimes for `17 ≤ p_n`)**:
For `17 ≤ nthPrime n`, distinct semiprimes `q₁ * q₂ ≠ q₁' * q₂'` (`q₁ ≤ q₂`, `q₁' ≤ q₂'` primes)
in `counterexampleInterval n` never share `q₂` with either prime factor of `q₁' * q₂'`. -/
theorem semiprime_large_factor_ne_of_mem_counterexampleInterval {n q₁ q₂ q₁' q₂' : ℕ}
    (hp17 : 17 ≤ nthPrime n)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hle : q₁ ≤ q₂)
    (hq₁' : q₁'.Prime) (hq₂' : q₂'.Prime) (hle' : q₁' ≤ q₂')
    (hm : q₁ * q₂ ∈ counterexampleInterval n)
    (hm' : q₁' * q₂' ∈ counterexampleInterval n)
    (hne : q₁ * q₂ ≠ q₁' * q₂') :
    q₂ ≠ q₂' ∧ q₂ ≠ q₁' := by
  set p := nthPrime n
  set s := Nat.sqrt p
  have hs4 : 4 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hm_mem : q₁ * q₂ ∈ counterexampleInterval n := hm
  have hm'_mem : q₁' * q₂' ∈ counterexampleInterval n := hm'
  rw [counterexampleInterval, Finset.mem_Ioc, counterexampleUpper_eq,
    floor_two_mul_sqrt_eq_natSqrt_four_mul] at hm hm'
  have hsq2 : s < q₂ := by
    by_contra hle_s
    have hq2_le : q₂ ≤ s := by omega
    have hmul_le : q₁ * q₂ ≤ s * s := Nat.mul_le_mul (le_trans hle hq2_le) hq2_le
    have hs_sq : s * s ≤ p := by simpa [sq] using Nat.sqrt_le' p
    omega
  have hp_lt : p < (s + 1) ^ 2 := Nat.lt_succ_sqrt' p
  have h4p_lt : 4 * p < (2 * (s + 1)) ^ 2 := by nlinarith
  have hsqrt4p_lt : Nat.sqrt (4 * p) < 2 * (s + 1) := Nat.sqrt_lt'.mpr h4p_lt
  have hU_lt : p + 1 + Nat.sqrt (4 * p) < (s + 1) * (s + 3) := by nlinarith
  refine ⟨?_, ?_⟩
  · intro heq
    subst heq
    have hadj := quot_sub_le_one_of_gt_sqrt_mul_mem_counterexampleInterval hsq2 hm_mem hm'_mem
    have hq1_ne : q₁ ≠ q₁' := fun h ↦ hne (by rw [h])
    have hbounds : p < 2 * q₂ ∧ 3 * q₂ ≤ p + 1 + Nat.sqrt (4 * p) := by
      rcases (by omega : q₁' = q₁ + 1 ∨ q₁ = q₁' + 1) with h | h
      · have hq1_2 : q₁ = 2 := two_three_of_adj_primes hq₁ (by rw [← h]; exact hq₁')
        have hq1'_3 : q₁' = 3 := by omega
        rw [hq1_2] at hm
        rw [hq1'_3] at hm'
        exact ⟨hm.1, hm'.2⟩
      · have hq1'_2 : q₁' = 2 := two_three_of_adj_primes hq₁' (by rw [← h]; exact hq₁)
        have hq1_3 : q₁ = 3 := by omega
        rw [hq1'_2] at hm'
        rw [hq1_3] at hm
        exact ⟨hm'.1, hm.2⟩
    have hq2_le : q₂ ≤ Nat.sqrt (4 * p) := by omega
    have hp1_le : p + 1 ≤ 2 * Nat.sqrt (4 * p) := by omega
    have hsqrt_sq : (Nat.sqrt (4 * p)) ^ 2 ≤ 4 * p := Nat.sqrt_le' (4 * p)
    nlinarith
  · intro heq
    subst heq
    rcases eq_or_lt_of_le hle' with rfl | hlt'
    · have hU_lt2 : counterexampleUpper n < (s + 2) ^ 2 :=
        counterexampleUpper_lt_sqrt_add_two_sq n
      rw [counterexampleUpper_eq, floor_two_mul_sqrt_eq_natSqrt_four_mul] at hU_lt2
      have hq2_lt : q₂ < s + 2 := by nlinarith
      have hq2_eq : q₂ = s + 1 := by omega
      rw [hq2_eq] at hm_mem hm'_mem hne
      have hadj := quot_sub_le_one_of_gt_sqrt_mul_mem_counterexampleInterval
        (by omega : s < s + 1) hm_mem hm'_mem
      have hq1_ne : q₁ ≠ s + 1 := fun h ↦ hne (by rw [h])
      have hq1_eq : q₁ = s := by omega
      have hs2 : s = 2 := two_three_of_adj_primes (by rw [← hq1_eq]; exact hq₁)
        (by rw [← hq2_eq]; exact hq₂)
      omega
    · have hq2_odd : q₂ % 2 = 1 := by
        rcases hq₂.eq_two_or_odd with rfl | hodd <;> omega
      have hq2'_odd : q₂' % 2 = 1 := by
        rcases hq₂'.eq_two_or_odd with rfl | hodd <;> omega
      have hgap : q₂ + 2 ≤ q₂' := by omega
      have hprod_ge : (s + 1) * (s + 3) ≤ q₂ * q₂' :=
        Nat.mul_le_mul (by omega) (by omega)
      dsimp only [p] at hU_lt
      omega

private lemma semiprime_iff_factor {m : ℕ} (hm0 : m ≠ 0)
    (hlen : m.primeFactorsList.length = 2) :
    ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≤ q₂ ∧ q₁ * q₂ = m := by
  match hL : m.primeFactorsList with
  | [a, b] =>
    have ha_mem : a ∈ m.primeFactorsList := by rw [hL]; simp
    have hb_mem : b ∈ m.primeFactorsList := by rw [hL]; simp
    have ha : a.Prime := Nat.prime_of_mem_primeFactorsList ha_mem
    have hb : b.Prime := Nat.prime_of_mem_primeFactorsList hb_mem
    have hprod : a * b = m := by simpa [hL] using Nat.prod_primeFactorsList hm0
    rcases le_total a b with hab | hba
    · exact ⟨a, b, ha, hb, hab, hprod⟩
    · exact ⟨b, a, hb, ha, hba, by rw [mul_comm, hprod]⟩
  | [] | [_] | _ :: _ :: _ :: _ =>
    simp [hL] at hlen

private lemma prime_dvd_multiset_prod {q : ℕ} (hq : q.Prime) :
    ∀ {M : Multiset ℕ}, q ∣ M.prod → ∃ m ∈ M, q ∣ m := by
  intro M
  induction M using Multiset.induction_on with
  | empty =>
    intro hdvd
    simp only [Multiset.prod_zero] at hdvd
    exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by have := hq.two_le; omega)
  | cons a s ih =>
    intro hdvd
    rw [Multiset.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with ha | hs
    · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
    · obtain ⟨m, hm, hqm⟩ := ih hs
      exact ⟨m, Multiset.mem_cons_of_mem hm, hqm⟩

/-- **T134.4 (Universal `B_k^×` Free Multiplicative Independence of Semiprimes in `counterexampleInterval n`)**:
For `17 ≤ nthPrime n`, any two multisets `M₁, M₂` of semiprimes (`primeFactorsList.length = 2`)
in `counterexampleInterval n` satisfy `M₁.prod = M₂.prod ↔ M₁ = M₂`. -/
theorem semiprime_multiset_prod_eq_iff_of_mem_counterexampleInterval {n : ℕ}
    (hp17 : 17 ≤ nthPrime n) {M₁ M₂ : Multiset ℕ}
    (hM₁ : ∀ m ∈ M₁, m ∈ counterexampleInterval n ∧ m.primeFactorsList.length = 2)
    (hM₂ : ∀ m ∈ M₂, m ∈ counterexampleInterval n ∧ m.primeFactorsList.length = 2) :
    M₁.prod = M₂.prod ↔ M₁ = M₂ := by
  refine ⟨?_, by rintro rfl; rfl⟩
  intro hprod
  induction M₁ using Multiset.induction_on generalizing M₂ with
  | empty =>
    by_contra hne
    obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero (Ne.symm hne)
    have hm_int := (hM₂ m hm).1
    rw [counterexampleInterval, Finset.mem_Ioc] at hm_int
    have hm_dvd : m ∣ M₂.prod := Multiset.dvd_prod hm
    rw [← hprod, Multiset.prod_zero] at hm_dvd
    have hm_le : m ≤ 1 := Nat.le_of_dvd Nat.one_pos hm_dvd
    omega
  | cons m M₁' ih =>
    have hm_info := hM₁ m (Multiset.mem_cons_self m M₁')
    have hm_int := hm_info.1
    have hm_gt : nthPrime n < m := (Finset.mem_Ioc.mp (by simpa [counterexampleInterval] using hm_int)).1
    have hm_pos : 0 < m := by omega
    obtain ⟨q₁, q₂, hq₁, hq₂, hle, hmul⟩ := semiprime_iff_factor hm_pos.ne' hm_info.2
    have hq2_dvd_m : q₂ ∣ m := ⟨q₁, by rw [← hmul, mul_comm]⟩
    have hm_dvd_M2 : m ∣ M₂.prod := by
      rw [← hprod, Multiset.prod_cons]
      exact dvd_mul_right m M₁'.prod
    obtain ⟨m', hm'_mem, hq2_dvd_m'⟩ := prime_dvd_multiset_prod hq₂ (dvd_trans hq2_dvd_m hm_dvd_M2)
    have hm'_info := hM₂ m' hm'_mem
    have hm'_int := hm'_info.1
    have hm'_gt : nthPrime n < m' := (Finset.mem_Ioc.mp (by simpa [counterexampleInterval] using hm'_int)).1
    have hm'_pos : 0 < m' := by omega
    obtain ⟨q₁', q₂', hq₁', hq₂', hle', hmul'⟩ := semiprime_iff_factor hm'_pos.ne' hm'_info.2
    have hq2_dvd_prod : q₂ ∣ q₁' * q₂' := by rwa [hmul']
    have hq2_eq : q₂ = q₁' ∨ q₂ = q₂' := by
      rcases hq₂.dvd_mul.mp hq2_dvd_prod with h1 | h2
      · exact Or.inl ((hq₁'.eq_one_or_self_of_dvd q₂ h1).resolve_left hq₂.ne_one)
      · exact Or.inr ((hq₂'.eq_one_or_self_of_dvd q₂ h2).resolve_left hq₂.ne_one)
    have hm_eq : m = m' := by
      by_contra hne
      have hne' : q₁ * q₂ ≠ q₁' * q₂' := by rwa [hmul, hmul']
      have hrigid := semiprime_large_factor_ne_of_mem_counterexampleInterval hp17
        hq₁ hq₂ hle hq₁' hq₂' hle'
        (by rwa [hmul]) (by rwa [hmul']) hne'
      rcases hq2_eq with h | h
      · exact hrigid.2 h
      · exact hrigid.1 h
    subst hm_eq
    obtain ⟨M₂', rfl⟩ := Multiset.exists_cons_of_mem hm'_mem
    have hprod' : M₁'.prod = M₂'.prod := by
      rw [Multiset.prod_cons, Multiset.prod_cons] at hprod
      exact Nat.mul_left_cancel hm_pos hprod
    have hM₁' : ∀ x ∈ M₁', x ∈ counterexampleInterval n ∧ x.primeFactorsList.length = 2 :=
      fun x hx ↦ hM₁ x (Multiset.mem_cons_of_mem hx)
    have hM₂' : ∀ x ∈ M₂', x ∈ counterexampleInterval n ∧ x.primeFactorsList.length = 2 :=
      fun x hx ↦ hM₂ x (Multiset.mem_cons_of_mem hx)
    rw [ih hM₁' hM₂' hprod']

end Andrica
