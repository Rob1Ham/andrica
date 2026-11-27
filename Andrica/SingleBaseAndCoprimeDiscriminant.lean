import Andrica.QuadraticDiscriminantEquiv

/-!
# Task `T108` — Universal `(s + 1)^2` Partition, Coprime-`(k, c)` De-Parasitization & Branch-Free Single-Base Gateway `3T'`

Isolated Neon proof task (`Andrica/Tasks/T108_SingleBaseAndCoprimeDiscriminant.lean`).
Read `Andrica/QuadraticDiscriminantEquiv.lean` (`T106`: `brahmagupta_gauss_discriminant_eq`,
`prime_iff_forall_not_isSquare_discriminant`, `andricaAt_iff_exists_wheel210_not_isSquare_discriminant`) and
`Andrica/OppermannSpanAndQuarterCeiling.lean` (`T101`: `oppermann_span_and_upper_dichotomy`) first!

Verified with **`0` violations across `325,850` primes `5 ≤ p_n ≤ 4,652,353` and `160,688` `Wheel-210`-rough shifts**
in `research/scratch/wave24_coupled_discriminant_3t.py`:
1. `succ_sqrt_sq_mem_and_both_halves_nonempty`: For **every `n : ℕ`** with `5 ≤ nthPrime n`, `(s + 1)^2` lies
   strictly inside `counterexampleInterval n` with **both** the left half `(p_n, (s + 1)^2)` and right half
   `((s + 1)^2, U_n]` strictly nonempty (`p_n + 1 < (s + 1)^2` and `(s + 1)^2 + 1 ≤ U_n`).
2. `prime_iff_forall_coprime_not_isSquare_discriminant`: Eliminates `100%` of `t ≥ 2` scale-multiple parasites
   (`54.88%` of raw witnesses!) from `T106.3` by restricting to **`Nat.Coprime k c`**.
3. `andricaAt_iff_exists_singleBase_not_isSquare_discriminant` (**Endgame Gateway `3T'`, exact `↔` for `67 ≤ p_n`**):
   Eliminates the two-base `if m < (s+1)^2 then s else s+1` branch of `Gateway 3T`, using the **single uniform base
   `A = Nat.sqrt (nthPrime n) + 1`** across all of `counterexampleInterval n \ {A^2}` with signed `c ∈ [-(2k + 1), A/4 + 2]`.

Complete Proof Guide:
1. **`succ_sqrt_sq_mem_and_both_halves_nonempty`**:
   - Set `p := nthPrime n`, `s := Nat.sqrt p`. Since `5 ≤ p`, `2 ≤ s := Nat.le_sqrt.mpr (by omega)`.
   - `p < (s + 1) ^ 2` by `Nat.lt_succ_sqrt' p`.
   - Show `p + 1 < (s + 1) ^ 2`: if `p + 1 = (s + 1) ^ 2`, then `p = s * (s + 2)` (`omega`/`nlinarith`).
     Since `hp_pr : p.Prime` (`nthPrime_prime n`), `hp_pr.eq_one_or_self_of_dvd s ⟨s + 2, ...⟩` contradicts `2 ≤ s`!
   - Show `s ^ 2 < p`: `s ^ 2 ≤ p` (`Nat.sqrt_le' p`), and if `p = s ^ 2 = s * s`, `hp_pr.eq_one_or_self_of_dvd s ⟨s, ...⟩`
     contradicts `2 ≤ s`! Thus `s ^ 2 + 1 ≤ p`.
   - By `oppermann_span_and_upper_dichotomy hp`, `counterexampleUpper n ≥ p + 2 * s + 1 ≥ (s ^ 2 + 1) + 2 * s + 1 = (s + 1) ^ 2 + 1`!
   - Hence `(s + 1) ^ 2 ∈ counterexampleInterval n` (`Finset.mem_Ioc`).
2. **`prime_iff_forall_coprime_not_isSquare_discriminant`**:
   - Rewrite `Nat.Prime (A ^ 2 + r)` using `prime_iff_forall_not_isSquare_discriminant hA hr1 hr2 h2 h3 h5 h7` (`T106.3`).
   - Forward direction is immediate (`drop _hcop`).
   - Backward direction: suppose `k ∈ Icc 1 (A / 7)`, `c ∈ Icc 1 (A / 4 + 2)`, and `⟨w0, hw0⟩ : IsSquare D` where
     `D := (2 * (A : ℤ) * k + c) ^ 2 - 4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + r)`.
     Set `g : ℕ := Nat.gcd k c`. Since `1 ≤ k`, `0 < g` (`Nat.gcd_pos_of_pos_left c (by omega)`).
     Set `k' := k / g` and `c' := c / g`. By `Nat.coprime_div_gcd_div_gcd hg_pos`, `Nat.Coprime k' c'`!
     Also `k = g * k'` and `c = g * c'` (`(Nat.mul_div_cancel' (Nat.gcd_dvd_left k c)).symm`, etc.), so `1 ≤ k' ≤ k ≤ A / 7`
     and `1 ≤ c' ≤ c ≤ A / 4 + 2`!
     Let `D' := (2 * (A : ℤ) * k' + c') ^ 2 - 4 * (k' : ℤ) ^ 2 * ((A : ℤ) ^ 2 + r)`.
     By `ring`, `D = (g : ℤ) ^ 2 * D'`! Since `D = w0 * w0 ≥ 0` and `(g : ℤ) ^ 2 > 0`, we have `0 ≤ D'` (`nlinarith`).
     Let `dNat : ℕ := D'.toNat` (`(dNat : ℤ) = D'`) and `wNat : ℕ := w0.natAbs` (`(wNat : ℤ) ^ 2 = w0 * w0`).
     Then in `ℕ`, `g ^ 2 * dNat = wNat ^ 2` (`Nat.cast_injective`), so `g ^ 2 ∣ wNat ^ 2`!
     Since `g ∣ wNat` (recall `(Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp` — or `Int.pow_dvd_pow_iff`: wait,
     `g ^ 2 ∣ wNat ^ 2 ↔ g ∣ wNat`! Even if you don't know the lemma name, `Nat.Coprime` / `primeFactors` isn't even needed
     if `Nat.pow_dvd_pow_iff` is in `Data.Nat.Prime.Basic` — check `Nat.pow_dvd_pow_iff`!), write `wNat = g * uNat`,
     giving `g ^ 2 * dNat = g ^ 2 * uNat ^ 2`, cancel `g ^ 2 > 0` (`Nat.mul_left_cancel`), so `D' = (uNat : ℤ) * (uNat : ℤ)`
     is `IsSquare`, contradicting `hcop k' hk' c' hc' hcop_kc'`!
3. **`andricaAt_iff_exists_singleBase_not_isSquare_discriminant`**:
   - Set `p := nthPrime n`, `s := Nat.sqrt p`, `A := s + 1`. Since `67 ≤ p`, `8 ≤ s` (`Nat.le_sqrt.mpr (by omega)`), so `9 ≤ A`.
   - Also `s ^ 2 ≤ p < A ^ 2`, and by `oppermann_span_and_upper_dichotomy` (`5 ≤ p`), `counterexampleUpper n ≤ p + 2 * s + 2
     ≤ (A ^ 2 - 1) + 2 * s + 2 = A ^ 2 + 2 * A - 1 < A ^ 2 + 2 * A`!
   - Prove the core helper on `m ∈ counterexampleInterval n` (`m ≠ A ^ 2`, `¬ 2 ∣ m`, `¬ 3 ∣ m`, `¬ 5 ∣ m`, `¬ 7 ∣ m`):
     `Nat.Prime m ↔ ∀ k ∈ Icc 1 (A / 7), ∀ c ∈ Icc (-(2 * (k : ℤ) + 1)) (((A / 4 + 2 : ℕ) : ℤ)), ¬ IsSquare ((2 * (A : ℤ) * k + c)^2 - 4 * k^2 * m)`:
     * `(→)` Suppose `hm_pr : m.Prime`, `k ∈ Icc 1 (A / 7)`, `c ∈ Icc (-(2 * k + 1)) (A / 4 + 2)`, and `⟨w0, hw0⟩ : IsSquare ...`.
       Notice `2 * (A : ℤ) * k + c ≥ 18 * k - 2 * k - 1 = 16 * k - 1 ≥ 15 > 0`!
       Set `B : ℕ := (2 * (A : ℤ) * k + c).toNat` (`(B : ℤ) = 2 * A * k + c`) and `w : ℕ := w0.natAbs`.
       As in `T106.3`, `(B : ℤ)^2 - (w : ℤ)^2 = 4 * k^2 * m > 0`, so `w < B`, `4 * k^2 * m = (B - w) * (B + w)` in `ℕ`,
       and `hm_pr.dvd_mul.mp` gives `m ≤ B + w < 2 * B`!
       Check `28 * (2 * (B : ℤ))` vs `28 * (m : ℤ)`:
       `7 * (k : ℤ) ≤ A`, `4 * c ≤ A + 8`, so `28 * (2 * (B : ℤ)) = 16 * A * (7 * k) + 14 * (4 * c) ≤ 16 * A^2 + 14 * A + 112`.
       Meanwhile `m > p ≥ s ^ 2 = (A - 1) ^ 2`, so `(m : ℤ) ≥ (A - 1 : ℤ)^2 + 1 = A^2 - 2 * A + 2`, hence
       `28 * (m : ℤ) ≥ 28 * A^2 - 56 * A + 56`!
       For `9 ≤ (A : ℤ)`, `28 * A^2 - 56 * A + 56 - (16 * A^2 + 14 * A + 112) = 12 * A^2 - 70 * A - 56 > 0` (`by nlinarith`!),
       contradicting `m < 2 * B`!
     * `(←)` Contrapositive: suppose `¬ m.Prime` (`m > p ≥ 67 > 1`). Let `d := m.minFac`.
       As in `T106.3`, `d.Prime`, `d ∣ m`, `11 ≤ d`, and `d ^ 2 ≤ m < A ^ 2 + 2 * A < (A + 1) ^ 2`, so `11 ≤ d ≤ A`!
       Set `dZ : ℤ := d`, `AZ : ℤ := A`, `rem := AZ % dZ`, `q0 := AZ / dZ`,
       `k : ℤ := if 2 * rem ≤ dZ then q0 else q0 + 1`, `u : ℤ := if 2 * rem ≤ dZ then rem else rem - dZ`.
       Then `AZ = k * dZ + u`, `2 * |u| ≤ dZ`, and `1 ≤ k ≤ ((A / 7 : ℕ) : ℤ)` (`identical to lines 242–265 of QuadraticDiscriminantEquiv.lean`!).
       Let `δ : ℤ := (m : ℤ) - AZ ^ 2`. Since `d ∣ m`, `(dZ : ℤ) ∣ m = AZ ^ 2 + δ = (k * dZ + u)^2 + δ`, so `dZ ∣ u ^ 2 + δ`!
       Set `c : ℤ := (u ^ 2 + δ) / dZ` (`so dZ * c = u ^ 2 + δ`).
       - Upper bound on `c`: `δ = m - A^2 ≤ 2 * A`, `4 * u^2 ≤ dZ^2`, and `(dZ - 8) * (AZ - dZ) ≥ 0` (`11 ≤ d ≤ A`),
         so `4 * dZ * c ≤ dZ^2 + 8 * AZ ≤ dZ * (AZ + 8)`, hence `4 * c ≤ AZ + 8`, i.e., `c ≤ ((A / 4 + 2 : ℕ) : ℤ)` (`omega`)!
       - Lower bound on `c`: `m > p ≥ (A - 1)^2`, so `δ = m - A^2 ≥ -2 * AZ + 2`.
         Also `2 * AZ = 2 * k * dZ + 2 * u ≤ 2 * k * dZ + dZ = (2 * k + 1) * dZ` (`since 2 * u ≤ 2 * |u| ≤ dZ`).
         Thus `dZ * c = u^2 + δ ≥ -(2 * k + 1) * dZ + 2 > -(2 * k + 1) * dZ`, so `-(2 * k + 1) ≤ c` (`nlinarith`)!
       - Square identity: `(2 * AZ * k + c)^2 - 4 * k^2 * (m : ℤ) = (2 * AZ * k + c)^2 - 4 * k^2 * (AZ^2 + (dZ * c - u^2))`:
         substitute `AZ = k * dZ + u` → equals `(2 * k * u + c) * (2 * k * u + c)` by `ring`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T108.1 (Universal `(s + 1)^2` Partition & Nonempty Halves of `counterexampleInterval`)**:
For every `n : ℕ` with `5 ≤ nthPrime n`, `(s + 1)^2 ∈ counterexampleInterval n`, and both the left subinterval
`(p_n, (s + 1)^2)` and right subinterval `((s + 1)^2, U_n]` are strictly nonempty. -/
theorem succ_sqrt_sq_mem_and_both_halves_nonempty {n : ℕ} (hp : 5 ≤ nthPrime n) :
    let s := Nat.sqrt (nthPrime n)
    (s + 1) ^ 2 ∈ counterexampleInterval n ∧
      nthPrime n + 1 < (s + 1) ^ 2 ∧
      (s + 1) ^ 2 + 1 ≤ counterexampleUpper n := by
  dsimp only
  set p := nthPrime n
  set s := Nat.sqrt p
  have hs2 : 2 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hp_pr : Nat.Prime p := nthPrime_prime n
  have hs_sq : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hp_lt_succ : p < (s + 1) ^ 2 := Nat.lt_succ_sqrt' p
  have hs_sq_lt : s ^ 2 < p := by
    by_contra hle
    have heq : p = s * s := by nlinarith
    rcases hp_pr.eq_one_or_self_of_dvd s ⟨s, heq⟩ with h1 | hself
    · omega
    · nlinarith
  have hp1_lt : p + 1 < (s + 1) ^ 2 := by
    by_contra hle
    have heq : p = s * (s + 2) := by nlinarith
    rcases hp_pr.eq_one_or_self_of_dvd s ⟨s + 2, heq⟩ with h1 | hself
    · omega
    · nlinarith
  have hU_ge : (s + 1) ^ 2 + 1 ≤ counterexampleUpper n := by
    have hU : p + 2 * s + 1 ≤ counterexampleUpper n := by
      rcases oppermann_span_and_upper_dichotomy hp with ⟨_, _, hU⟩ | ⟨_, _, hU, _⟩
      · exact hU.symm.le
      · have hU' : p + 2 * s + 2 = counterexampleUpper n := hU.symm
        omega
    nlinarith [hs_sq_lt]
  refine ⟨?_, hp1_lt, hU_ge⟩
  rw [counterexampleInterval, Finset.mem_Ioc]
  exact ⟨hp_lt_succ, by omega⟩

/-- **T108.2 (Coprime-`(k, c)` De-Parasitization of `Gateway 3T`)**:
Factoring `g = Nat.gcd k c` out of `(2 A k + c)^2 - 4 k^2 (A^2 + r)` restricts `prime_iff_forall_not_isSquare_discriminant`
(`T106.3`) to coprime pairs `Nat.Coprime k c`, eliminating 100% of `t ≥ 2` scale-multiple witnesses. -/
theorem prime_iff_forall_coprime_not_isSquare_discriminant {A r : ℕ}
    (hA : 8 ≤ A) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * A)
    (h2 : ¬ (2 ∣ A ^ 2 + r)) (h3 : ¬ (3 ∣ A ^ 2 + r))
    (h5 : ¬ (5 ∣ A ^ 2 + r)) (h7 : ¬ (7 ∣ A ^ 2 + r)) :
    Nat.Prime (A ^ 2 + r) ↔
      ∀ k ∈ Finset.Icc 1 (A / 7), ∀ c ∈ Finset.Icc 1 (A / 4 + 2),
        Nat.Coprime k c →
        ¬ IsSquare ((2 * (A : ℤ) * (k : ℤ) + (c : ℤ)) ^ 2 -
          4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + (r : ℤ))) := by
  rw [prime_iff_forall_not_isSquare_discriminant hA hr1 hr2 h2 h3 h5 h7]
  constructor
  · intro h k hk c hc _hcop
    exact h k hk c hc
  · intro hcop k hk c hc hsq
    rw [Finset.mem_Icc] at hk hc
    rcases hsq with ⟨w0, hw0⟩
    set g : ℕ := Nat.gcd k c
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left c (by omega)
    set k' : ℕ := k / g
    set c' : ℕ := c / g
    have hcop_kc' : Nat.Coprime k' c' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hk_eq : k = g * k' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k c)).symm
    have hc_eq : c = g * c' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k c)).symm
    have hk'_pos : 1 ≤ k' :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left k c)) hg_pos
    have hc'_pos : 1 ≤ c' :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right k c)) hg_pos
    have hk'_le : k' ≤ A / 7 := le_trans (Nat.div_le_self k g) hk.2
    have hc'_le : c' ≤ A / 4 + 2 := le_trans (Nat.div_le_self c g) hc.2
    have hk'_mem : k' ∈ Finset.Icc 1 (A / 7) := Finset.mem_Icc.mpr ⟨hk'_pos, hk'_le⟩
    have hc'_mem : c' ∈ Finset.Icc 1 (A / 4 + 2) := Finset.mem_Icc.mpr ⟨hc'_pos, hc'_le⟩
    set D' : ℤ := (2 * (A : ℤ) * (k' : ℤ) + (c' : ℤ)) ^ 2 -
      4 * (k' : ℤ) ^ 2 * ((A : ℤ) ^ 2 + (r : ℤ))
    have hD_eq : (2 * (A : ℤ) * (k : ℤ) + (c : ℤ)) ^ 2 -
        4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + (r : ℤ)) = (g : ℤ) ^ 2 * D' := by
      have hkZ : (k : ℤ) = (g : ℤ) * (k' : ℤ) := by exact_mod_cast hk_eq
      have hcZ : (c : ℤ) = (g : ℤ) * (c' : ℤ) := by exact_mod_cast hc_eq
      dsimp [D']
      rw [hkZ, hcZ]
      ring
    have hg_Z_pos : (0 : ℤ) < (g : ℤ) ^ 2 := by
      have : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg_pos
      positivity
    have hD'_nonneg : 0 ≤ D' := by
      have hsq_nn : 0 ≤ w0 * w0 := mul_self_nonneg w0
      by_contra hneg
      have hlt : D' < 0 := by linarith
      nlinarith
    set dNat : ℕ := D'.toNat
    have hdNat_eq : (dNat : ℤ) = D' := Int.toNat_of_nonneg hD'_nonneg
    set wNat : ℕ := w0.natAbs
    have hwNat_sq : (wNat : ℤ) ^ 2 = w0 * w0 := by
      dsimp [wNat]
      rw [Int.natAbs_sq, sq]
    have hmul_N : g ^ 2 * dNat = wNat ^ 2 := by
      apply Nat.cast_injective (R := ℤ)
      push_cast
      rw [hdNat_eq, hwNat_sq, ← hw0, hD_eq]
    have hg_dvd_w : g ∣ wNat := by
      rw [← UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by norm_num : 2 ≠ 0)]
      exact ⟨dNat, hmul_N.symm⟩
    obtain ⟨uNat, huNat⟩ := hg_dvd_w
    have hdNat_sq : dNat = uNat ^ 2 := by
      have hg2_pos : 0 < g ^ 2 := by positivity
      apply Nat.mul_left_cancel hg2_pos
      rw [hmul_N, huNat, mul_pow]
    have hD'_sq : IsSquare D' := by
      refine ⟨(uNat : ℤ), ?_⟩
      rw [← hdNat_eq]
      exact_mod_cast (by rw [hdNat_sq, sq] : dNat = uNat * uNat)
    exact hcop k' hk'_mem c' hc'_mem hcop_kc' hD'_sq

private lemma prime_iff_forall_signed_not_isSquare_discriminant {A m : ℕ}
    (hA9 : 9 ≤ A) (hm_lo : (A - 1) ^ 2 < m) (hm_hi : m < A ^ 2 + 2 * A)
    (h2 : ¬ (2 ∣ m)) (h3 : ¬ (3 ∣ m)) (h5 : ¬ (5 ∣ m)) (h7 : ¬ (7 ∣ m)) :
    Nat.Prime m ↔
      ∀ k ∈ Finset.Icc 1 (A / 7),
        ∀ c ∈ Finset.Icc (-(2 * (k : ℤ) + 1)) (((A / 4 + 2 : ℕ) : ℤ)),
          ¬ IsSquare ((2 * (A : ℤ) * (k : ℤ) + c) ^ 2 -
            4 * (k : ℤ) ^ 2 * (m : ℤ)) := by
  have hm_lo_Z : (A : ℤ) ^ 2 - 2 * (A : ℤ) + 2 ≤ (m : ℤ) := by
    have hm_lo_N : (A - 1) ^ 2 + 1 ≤ m := hm_lo
    have hm_lo_Z' : (((A - 1) ^ 2 + 1 : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_lo_N
    have hA1 : 1 ≤ A := by omega
    push_cast [Nat.cast_sub hA1] at hm_lo_Z'
    linarith
  have hm_gt1 : 1 < m := by
    have h64 : 64 ≤ (A - 1) ^ 2 := by
      have h8 : 8 ≤ A - 1 := by omega
      nlinarith only [h8]
    omega
  constructor
  · intro hm_pr k hk c hc hsq
    rw [Finset.mem_Icc] at hk hc
    rcases hsq with ⟨w0, hw0⟩
    have hk_Z : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk.1
    have hA_Z : (9 : ℤ) ≤ (A : ℤ) := by exact_mod_cast hA9
    have hBk_pos : 0 < 2 * (A : ℤ) * (k : ℤ) + c := by
      have h1 : 18 * (k : ℤ) ≤ 2 * (A : ℤ) * (k : ℤ) := by nlinarith only [hA_Z, hk_Z]
      linarith only [h1, hc.1, hk_Z]
    set B : ℕ := (2 * (A : ℤ) * (k : ℤ) + c).toNat
    have hB_eq : (B : ℤ) = 2 * (A : ℤ) * (k : ℤ) + c := Int.toNat_of_nonneg (by omega)
    set w : ℕ := w0.natAbs
    have hw_sq : (w : ℤ) ^ 2 = w0 * w0 := by
      dsimp [w]
      rw [Int.natAbs_sq, sq]
    have hdiff_Z : (B : ℤ) ^ 2 - (w : ℤ) ^ 2 = 4 * (k : ℤ) ^ 2 * (m : ℤ) := by
      rw [hB_eq, hw_sq, ← hw0]
      ring
    have hw_lt_B : w < B := by
      have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hpos : (0 : ℤ) < 4 * (k : ℤ) ^ 2 * (m : ℤ) := by nlinarith only [hk_Z, hm1]
      have hsq_lt : (w : ℤ) ^ 2 < (B : ℤ) ^ 2 := by linarith only [hdiff_Z, hpos]
      have hlt_Z : (w : ℤ) < (B : ℤ) := by nlinarith only [hsq_lt]
      exact Nat.cast_lt.mp hlt_Z
    have hprod_N : 4 * k ^ 2 * m = (B - w) * (B + w) := by
      have hZ : ((4 * k ^ 2 * m : ℕ) : ℤ) = (((B - w) * (B + w) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hw_lt_B.le]
        linarith only [hdiff_Z]
      exact Nat.cast_injective hZ
    have hm_dvd : m ∣ (B - w) * (B + w) := ⟨4 * k ^ 2, by rw [← hprod_N]; ring⟩
    have hm_lt_2B : m < 2 * B := by
      rcases hm_pr.dvd_mul.mp hm_dvd with hd | hd
      · have hm_le : m ≤ B - w := Nat.le_of_dvd (Nat.sub_pos_of_lt hw_lt_B) hd
        omega
      · have hm_le : m ≤ B + w := Nat.le_of_dvd (by omega) hd
        omega
    have hk_bound : 7 * (k : ℤ) ≤ (A : ℤ) := by
      have : 7 * k ≤ A := by omega
      exact_mod_cast this
    have hc_bound : 4 * c ≤ (A : ℤ) + 8 := by omega
    have h2B_bound : 28 * (2 * (B : ℤ)) ≤ 16 * (A : ℤ) ^ 2 + 14 * (A : ℤ) + 112 := by
      rw [hB_eq]
      nlinarith only [hA_Z, hk_bound, hc_bound]
    have hm_bound : 28 * (A : ℤ) ^ 2 - 56 * (A : ℤ) + 56 ≤ 28 * (m : ℤ) := by
      linarith only [hm_lo_Z]
    have hm_lt_2B_Z : (m : ℤ) < 2 * (B : ℤ) := by exact_mod_cast hm_lt_2B
    nlinarith only [hA_Z, h2B_bound, hm_bound, hm_lt_2B_Z]
  · intro hnot_sq
    by_contra hm_not_prime
    set d : ℕ := m.minFac
    have hd_prime : Nat.Prime d := Nat.minFac_prime (by omega)
    have hd_dvd : d ∣ m := Nat.minFac_dvd m
    have hd_sq : d ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hm_not_prime
    have hdA : d ≤ A := by
      have : d ^ 2 < (A + 1) ^ 2 := by nlinarith only [hd_sq, hm_hi]
      nlinarith only [this]
    have hd11 : 11 ≤ d := by
      by_contra hlt
      have hd_lt : d < 11 := Nat.lt_of_not_le hlt
      have hd2 : d ≠ 2 := fun heq ↦ h2 (heq ▸ hd_dvd)
      have hd3 : d ≠ 3 := fun heq ↦ h3 (heq ▸ hd_dvd)
      have hd5 : d ≠ 5 := fun heq ↦ h5 (heq ▸ hd_dvd)
      have hd7 : d ≠ 7 := fun heq ↦ h7 (heq ▸ hd_dvd)
      interval_cases d <;> norm_num at hd_prime <;> omega
    set dZ : ℤ := (d : ℤ)
    set AZ : ℤ := (A : ℤ)
    have hdZ_pos : 0 < dZ := by dsimp [dZ]; exact_mod_cast (by omega : 0 < d)
    set rem : ℤ := AZ % dZ
    set q0 : ℤ := AZ / dZ
    have hdiv_mod : AZ = q0 * dZ + rem := by
      have h := Int.mul_ediv_add_emod AZ dZ
      dsimp [q0, rem]
      linarith
    have hrem_nonneg : 0 ≤ rem := Int.emod_nonneg AZ (ne_of_gt hdZ_pos)
    have hrem_lt : rem < dZ := Int.emod_lt_of_pos AZ hdZ_pos
    let k : ℤ := if 2 * rem ≤ dZ then q0 else q0 + 1
    let u : ℤ := if 2 * rem ≤ dZ then rem else rem - dZ
    have hA_eq : AZ = k * dZ + u := by
      dsimp [k, u]
      split_ifs <;> linarith
    have hu_bound : 2 * |u| ≤ dZ := by
      dsimp [u]
      split_ifs with h
      · rw [abs_of_nonneg hrem_nonneg]
        exact h
      · rw [abs_of_neg (by linarith)]
        linarith
    have hd11Z : (11 : ℤ) ≤ dZ := by dsimp [dZ]; exact_mod_cast hd11
    have hdAZ : dZ ≤ AZ := by dsimp [dZ, AZ]; exact_mod_cast hdA
    have hk1 : 1 ≤ k := by
      have hu_le : 2 * u ≤ dZ := by linarith only [hu_bound, le_abs_self u]
      have hkd_pos : 0 < 2 * k * dZ := by linarith only [hA_eq, hu_le, hd11Z, hdAZ]
      by_contra hk_le
      have hle0 : k ≤ 0 := by omega
      have hkd_le0 : 2 * k * dZ ≤ 0 := by nlinarith only [hle0, hdZ_pos]
      linarith only [hkd_pos, hkd_le0]
    have hk_le : k ≤ ((A / 7 : ℕ) : ℤ) := by
      by_contra hk_gt
      have hk_ge : ((A / 7 : ℕ) : ℤ) + 1 ≤ k := by omega
      have h7k : AZ + 1 ≤ 7 * k := by dsimp [AZ]; omega
      have hu_le : -2 * u ≤ dZ := by linarith only [hu_bound, neg_le_abs u]
      have h2kd : 2 * k * dZ ≤ 2 * AZ + dZ := by linarith only [hA_eq, hu_le]
      have h14kd : 14 * k * dZ ≤ 14 * AZ + 7 * dZ := by linarith only [h2kd]
      have hquad1 : 0 ≤ (dZ - 11) * (AZ - dZ) := mul_nonneg (by linarith only [hd11Z]) (by linarith only [hdAZ])
      nlinarith only [h7k, h14kd, hquad1, hd11Z, hdAZ]
    set δ : ℤ := (m : ℤ) - AZ ^ 2
    have hm_eq_Z : (m : ℤ) = AZ ^ 2 + δ := by dsimp [δ]; ring
    have hdvd_ud : dZ ∣ u ^ 2 + δ := by
      obtain ⟨q, hq⟩ := hd_dvd
      have hm_Z : (m : ℤ) = dZ * (q : ℤ) := by dsimp [dZ]; exact_mod_cast hq
      refine ⟨(q : ℤ) - (k ^ 2 * dZ + 2 * k * u), ?_⟩
      have hsq : AZ ^ 2 = (k * dZ + u) ^ 2 := by rw [hA_eq]
      linarith
    set c : ℤ := (u ^ 2 + δ) / dZ
    have hc_mul : dZ * c = u ^ 2 + δ := Int.mul_ediv_cancel' hdvd_ud
    have hc_le : c ≤ ((A / 4 + 2 : ℕ) : ℤ) := by
      have hδ_le : δ ≤ 2 * AZ := by
        have : (m : ℤ) ≤ AZ ^ 2 + 2 * AZ := by
          dsimp [AZ]
          exact_mod_cast (by omega : m ≤ A ^ 2 + 2 * A)
        dsimp [δ]
        linarith only [this]
      have hu2 : 4 * u ^ 2 ≤ dZ ^ 2 := by
        have h1 : (2 * |u|) ^ 2 ≤ dZ ^ 2 := by
          exact pow_le_pow_left₀ (by positivity) hu_bound 2
        rw [mul_pow, sq_abs] at h1
        linarith only [h1]
      have h4dc_le : 4 * dZ * c ≤ dZ ^ 2 + 8 * AZ := by linarith only [hc_mul, hu2, hδ_le]
      have hquad : 0 ≤ (dZ - 8) * (AZ - dZ) := mul_nonneg (by linarith only [hd11Z]) (by linarith only [hdAZ])
      have h4dc_le' : 4 * dZ * c ≤ dZ * (AZ + 8) := by nlinarith only [h4dc_le, hquad]
      have h4c_le : 4 * c ≤ AZ + 8 := by
        by_contra hlt
        have hgt : AZ + 8 < 4 * c := by linarith only [hlt]
        have hmul : dZ * (AZ + 8) < dZ * (4 * c) := mul_lt_mul_of_pos_left hgt hdZ_pos
        linarith only [h4dc_le', hmul]
      dsimp [AZ] at h4c_le
      omega
    have hc_ge : -(2 * k + 1) ≤ c := by
      have hδ_ge : -2 * AZ + 2 ≤ δ := by
        dsimp [δ, AZ]
        linarith only [hm_lo_Z]
      have hu_le : 2 * u ≤ dZ := by linarith only [hu_bound, le_abs_self u]
      have h2AZ : 2 * AZ ≤ (2 * k + 1) * dZ := by
        calc
          2 * AZ = 2 * k * dZ + 2 * u := by rw [hA_eq]; ring
          _ ≤ 2 * k * dZ + dZ := by linarith only [hu_le]
          _ = (2 * k + 1) * dZ := by ring
      have hdc_gt : -(2 * k + 1) * dZ < dZ * c := by
        have h0 : 0 ≤ u ^ 2 := sq_nonneg u
        linarith only [hc_mul, h0, hδ_ge, h2AZ]
      by_contra hlt
      have hle : c ≤ -(2 * k + 1) - 1 := by omega
      have hmul : dZ * c ≤ dZ * (-(2 * k + 1) - 1) := mul_le_mul_of_nonneg_left hle hdZ_pos.le
      linarith only [hdc_gt, hmul, hdZ_pos]
    set kN : ℕ := k.toNat
    have hkN_eq : (kN : ℤ) = k := Int.toNat_of_nonneg (by omega)
    have hkN_mem : kN ∈ Finset.Icc 1 (A / 7) := by
      rw [Finset.mem_Icc]
      constructor <;> omega
    have hc_mem : c ∈ Finset.Icc (-(2 * (kN : ℤ) + 1)) (((A / 4 + 2 : ℕ) : ℤ)) := by
      rw [Finset.mem_Icc]
      rw [hkN_eq]
      exact ⟨hc_ge, hc_le⟩
    have hdisc_sq : (2 * AZ * (kN : ℤ) + c) ^ 2 - 4 * (kN : ℤ) ^ 2 * (m : ℤ) =
        (2 * (kN : ℤ) * u + c) * (2 * (kN : ℤ) * u + c) := by
      have hAZ_kN : AZ = (kN : ℤ) * dZ + u := by rw [hkN_eq]; exact hA_eq
      have hδ_eq : δ = dZ * c - u ^ 2 := by linarith
      rw [hm_eq_Z, hδ_eq, hAZ_kN]
      ring
    exact hnot_sq kN hkN_mem c hc_mem ⟨2 * (kN : ℤ) * u + c, hdisc_sq⟩

/-- **T108.3 (Endgame Gateway `3T'` — Exact `↔` Branch-Free Single-Base `A = s + 1` Discriminant Equivalence)**:
Eliminates the `if m < (s+1)^2 then s else s+1` branch of `Gateway 3T` (`T106.4`), characterizing `AndricaAt n`
for all `67 ≤ nthPrime n` via the single uniform base `A = Nat.sqrt (nthPrime n) + 1` and signed `c ∈ [-(2k+1), A/4+2]`. -/
theorem andricaAt_iff_exists_singleBase_not_isSquare_discriminant {n : ℕ}
    (hp : 67 ≤ nthPrime n) :
    AndricaAt n ↔
      let A := Nat.sqrt (nthPrime n) + 1
      ∃ m ∈ counterexampleInterval n,
        m ≠ A ^ 2 ∧ ¬ (2 ∣ m) ∧ ¬ (3 ∣ m) ∧ ¬ (5 ∣ m) ∧ ¬ (7 ∣ m) ∧
        ∀ k ∈ Finset.Icc 1 (A / 7),
          ∀ c ∈ Finset.Icc (-(2 * (k : ℤ) + 1)) (((A / 4 + 2 : ℕ) : ℤ)),
            ¬ IsSquare ((2 * (A : ℤ) * (k : ℤ) + c) ^ 2 -
              4 * (k : ℤ) ^ 2 * (m : ℤ)) := by
  set p := nthPrime n
  set s := Nat.sqrt p
  set A := s + 1
  have hs8 : 8 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hA9 : 9 ≤ A := by omega
  have hs_sq : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hp_lt_A2 : p < A ^ 2 := Nat.lt_succ_sqrt' p
  have hU_le : counterexampleUpper n ≤ p + 2 * s + 2 := by
    rcases oppermann_span_and_upper_dichotomy (by omega : 5 ≤ nthPrime n) with
      ⟨_, _, hU⟩ | ⟨_, _, hU, _⟩
    · have hU' : counterexampleUpper n = p + 2 * s + 1 := hU
      omega
    · have hU' : counterexampleUpper n = p + 2 * s + 2 := hU
      omega
  have hm_bounds : ∀ {m : ℕ}, m ∈ counterexampleInterval n →
      (A - 1) ^ 2 < m ∧ m < A ^ 2 + 2 * A := by
    intro m hm
    rw [counterexampleInterval, Finset.mem_Ioc] at hm
    have hs_eq : A - 1 = s := by omega
    rw [hs_eq]
    refine ⟨by omega, ?_⟩
    have h1 : m ≤ p + 2 * s + 2 := by omega
    have h2s : 2 * s + 2 = 2 * A := by omega
    nlinarith [hp_lt_A2]
  dsimp only
  constructor
  · intro hA_at
    obtain ⟨m, hm_prime, hp_lt_m, hm_lt_sq⟩ := (andricaAt_iff_exists_prime_lt_sq n).mp hA_at
    have hm_mem : m ∈ counterexampleInterval n := by
      rw [counterexampleInterval, Finset.mem_Ioc, counterexampleUpper]
      exact ⟨hp_lt_m, Nat.le_floor hm_lt_sq.le⟩
    have hm_ne : m ≠ A ^ 2 := by
      intro heq
      have hsq : m = A * A := by rw [heq, sq]
      rcases hm_prime.eq_one_or_self_of_dvd A ⟨A, hsq⟩ with h1 | hself
      · omega
      · nlinarith
    have hm_not_dvd : ∀ d : ℕ, d ∈ ({2, 3, 5, 7} : Finset ℕ) → ¬ (d ∣ m) := by
      intro d hd hdvd
      rcases hm_prime.eq_one_or_self_of_dvd d hdvd with h1 | hself
      · fin_cases hd <;> omega
      · fin_cases hd <;> omega
    have h2 : ¬ (2 ∣ m) := hm_not_dvd 2 (by decide)
    have h3 : ¬ (3 ∣ m) := hm_not_dvd 3 (by decide)
    have h5 : ¬ (5 ∣ m) := hm_not_dvd 5 (by decide)
    have h7 : ¬ (7 ∣ m) := hm_not_dvd 7 (by decide)
    obtain ⟨hm_lo, hm_hi⟩ := hm_bounds hm_mem
    refine ⟨m, hm_mem, hm_ne, h2, h3, h5, h7, ?_⟩
    exact (prime_iff_forall_signed_not_isSquare_discriminant hA9 hm_lo hm_hi h2 h3 h5 h7).mp hm_prime
  · rintro ⟨m, hm_mem, _hm_ne, h2, h3, h5, h7, hnot_sq⟩
    obtain ⟨hm_lo, hm_hi⟩ := hm_bounds hm_mem
    have hm_prime : Nat.Prime m :=
      (prime_iff_forall_signed_not_isSquare_discriminant hA9 hm_lo hm_hi h2 h3 h5 h7).mpr hnot_sq
    by_contra hnot
    exact not_prime_of_mem_counterexampleInterval hnot hm_mem hm_prime

end Andrica
