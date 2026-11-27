import Andrica.Counterexample
import Andrica.SymmetricDivisorSumIdentity

/-!
# Task `T100` — Universal Oppermann Positive-Definite Norm Sub-Block & Centered Brahmagupta–Gauss Cofactor Gateway (`3S`)

Isolated Neon proof task (`Andrica/Tasks/T100_OppermannQuadraticNormGateway.lean`).
Read `Andrica/Equivalences.lean` (`andricaAt_iff_exists_prime_gap_sq`), `Andrica/Counterexample.lean`
(`counterexampleInterval`, `counterexampleUpper_eq`), and `Andrica/SymmetricDivisorSumIdentity.lean`
(`not_isSquare_counterexampleUpper` — `(s + 1)^2 < U_n < (s + 2)^2`) first!

Verified with `0` violations across all `41,538` primes `< 500,000` (including `n = 0, p = 2` and `n = 1, p = 3`)
in `research/scratch/wave22_gate0_t100.py`:
1. `oppermann_norm_block_subset_counterexampleInterval`: For **every `n : ℕ`** (`zero` cutoff!), let `p := nthPrime n`
   and `s := Nat.sqrt p`:
   - If `p ≤ s * (s + 1)` (Oppermann lower half), `s^2 + r ∈ counterexampleInterval n` for all `r ∈ Ioc (p - s^2) (2 * s)` (`≥ s` consecutive shifts).
   - If `s * (s + 1) < p` (Oppermann upper half), `(s + 1)^2 + r ∈ counterexampleInterval n` for all `r ∈ Icc 1 (s + 2)` (`s + 2` consecutive shifts).
2. `exists_brahmagupta_gauss_cofactor_of_dvd`: Exact centered Brahmagupta–Gauss cofactor reduction: if `d ≥ 1`, `r ≥ 1`,
   and `d ∣ A^2 + r`, writing `A = k * d + u` with `2 * |u| ≤ d` yields `c := (u^2 + r) / d ≥ 1` with `4 * d * c ≤ d^2 + 4 * r`
   and `c * ((A^2 + r) / d) = v^2 + r * k^2`!
3. `andricaAt_of_oppermann_quadratic_norm_obstruction` (**Endgame Gateway 3S**): Couples the single global archimedean
   base `A ∈ {s, s + 1}` across `≥ s` consecutive positive shifts `r` via `c * q = v^2 + r * k^2`!

Proof Guide:
1. **`oppermann_norm_block_subset_counterexampleInterval`**:
   - Recall `m ∈ counterexampleInterval n ↔ nthPrime n < m ∧ m ≤ counterexampleUpper n` (check exact `Finset.Ioc` definition of `counterexampleInterval n` in `Andrica/Counterexample.lean`!).
   - Note `s ^ 2 ≤ p` (`Nat.sqrt_le' p`) and `p < (s + 1) ^ 2` (`Nat.lt_succ_sqrt' p`).
   - **Lower half (`p ≤ s * (s + 1)`)**:
     For `r ∈ Finset.Ioc (p - s ^ 2) (2 * s)`: `p < s ^ 2 + r` (`omega`) and `s ^ 2 + r ≤ s ^ 2 + 2 * s < (s + 1) ^ 2`.
     Show `(s + 1) ^ 2 ≤ counterexampleUpper n`: `(s : ℝ) ≤ Real.sqrt (p : ℝ)` (`Real.le_sqrt_of_sq_le`), so
     `((s + 1) ^ 2 : ℝ) = ((s : ℝ) + 1) ^ 2 ≤ (Real.sqrt (p : ℝ) + 1) ^ 2`, hence `(s + 1) ^ 2 ≤ ⌊(Real.sqrt (p : ℝ) + 1) ^ 2⌋₊ = counterexampleUpper n` (`Nat.le_floor`)!
   - **Upper half (`s * (s + 1) < p`)**:
     Here `s ^ 2 + s + 1 ≤ p`. Then `(2 * s + 1) ^ 2 = 4 * s ^ 2 + 4 * s + 1 < 4 * p`, so `(2 * (s : ℝ) + 1) ^ 2 ≤ 4 * (p : ℝ) = (2 * Real.sqrt (p : ℝ)) ^ 2` (`Real.sq_sqrt`), hence `2 * (s : ℝ) + 1 ≤ 2 * Real.sqrt (p : ℝ)` (`nlinarith [Real.sqrt_nonneg (p : ℝ)]`), so `2 * s + 1 ≤ ⌊2 * Real.sqrt (p : ℝ)⌋₊` (`Nat.le_floor`).
     By `counterexampleUpper_eq n`, `counterexampleUpper n = p + 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ ≥ (s^2 + s + 1) + 1 + (2 * s + 1) = (s + 1)^2 + s + 2`!
     For `r ∈ Finset.Icc 1 (s + 2)`, `p < (s + 1)^2 < (s + 1)^2 + r ≤ (s + 1)^2 + s + 2 ≤ counterexampleUpper n`!
2. **`exists_brahmagupta_gauss_cofactor_of_dvd`**:
   - Set `dZ : ℤ := d`, `AZ : ℤ := A`, `rZ : ℤ := r`, `rem : ℤ := AZ % dZ`, `q0 : ℤ := AZ / dZ`.
   - Note `AZ = dZ * q0 + rem` (`(Int.ediv_add_emod AZ dZ).symm`), `0 ≤ rem` (`Int.emod_nonneg _ (by positivity)`), and `rem < dZ` (`Int.emod_lt_of_pos _ (by positivity)`).
   - Define `(k, u) : ℤ × ℤ := if 2 * rem ≤ dZ then (q0, rem) else (q0 + 1, rem - dZ)`.
     Check `AZ = k * dZ + u` (`split_ifs <;> ring_nf; linarith`) and `2 * |u| ≤ dZ` (`split_ifs` + `abs_of_nonneg` / `abs_of_neg`).
   - From `hdvd : d ∣ A ^ 2 + r`, get `q : ℕ` (`q = (A ^ 2 + r) / d`) with `A ^ 2 + r = d * q`, so `AZ ^ 2 + rZ = dZ * (q : ℤ)`.
   - Observe `u ^ 2 + rZ = (AZ ^ 2 + rZ) - dZ * (k ^ 2 * dZ + 2 * k * u)` (`subst AZ = k * dZ + u; ring`!), so `dZ ∣ u ^ 2 + rZ`!
   - Also `AZ * u + rZ = k * dZ * u + (u ^ 2 + rZ)`, so `dZ ∣ AZ * u + rZ`!
   - Set `v : ℤ := (AZ * u + rZ) / dZ` (`so dZ * v = AZ * u + rZ` via `Int.mul_ediv_cancel'`) and `cZ : ℤ := (u ^ 2 + rZ) / dZ` (`so dZ * cZ = u ^ 2 + rZ`).
   - Since `u ^ 2 + rZ ≥ 1` and `dZ ≥ 1`, `1 ≤ cZ` (`by nlinarith` since `cZ ≤ 0 → dZ * cZ ≤ 0`!), so `c := cZ.toNat` has `1 ≤ c` and `(c : ℤ) = cZ`!
   - Check `4 * d * c ≤ d ^ 2 + 4 * r`: in `ℤ`, `4 * dZ * cZ = 4 * (u ^ 2 + rZ) = (2 * |u|) ^ 2 + 4 * rZ ≤ dZ ^ 2 + 4 * rZ` (`sq_abs` + `nlinarith`), then `exact_mod_cast`!
   - Check `(c : ℤ) * (q : ℤ) = v ^ 2 + rZ * k ^ 2`: multiply by `dZ ^ 2` (`ne_of_gt (by positivity : (0 : ℤ) < dZ ^ 2)`):
     `dZ ^ 2 * ((c : ℤ) * (q : ℤ)) = (dZ * cZ) * (dZ * (q : ℤ)) = (u ^ 2 + rZ) * ((k * dZ + u) ^ 2 + rZ)` and
     `dZ ^ 2 * (v ^ 2 + rZ * k ^ 2) = (dZ * v) ^ 2 + rZ * dZ ^ 2 * k ^ 2 = (k * dZ * u + u ^ 2 + rZ) ^ 2 + rZ * dZ ^ 2 * k ^ 2` — identical by `ring`! Cancel `dZ ^ 2` with `mul_left_cancel₀`!
3. **`andricaAt_of_oppermann_quadratic_norm_obstruction`**:
   - Suppose `¬ AndricaAt n`. Then every `m ∈ counterexampleInterval n` is composite (`not prime` via `andricaAt_iff_exists_prime_gap_sq` / `not_prime_of_mem_counterexampleInterval`, check `Andrica/Counterexample.lean`!).
   - Also `m ≤ counterexampleUpper n < (s + 2) ^ 2` (`not_isSquare_counterexampleUpper` or `(√p + 1)^2 < (s + 2)^2` since `√p < s + 1`!).
   - Since `m ≥ p + 1 ≥ 3` (`m ≠ 1`) and `¬ m.Prime`, `2 ≤ m.minFac` (`Nat.minFac_prime`) and `m.minFac ^ 2 ≤ m < (s + 2) ^ 2` (`Nat.minFac_sq_le_self`), so `m.minFac ≤ s + 1`, i.e., `d := m.minFac ∈ Finset.Icc 2 (s + 1)` and `d ∣ m`!
   - Apply `T100.1` + `T100.2` to get a contradiction!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T100.1 (Universal All-`n` Oppermann Positive-Definite Norm Sub-Block Dichotomy)**:
For every `n : ℕ` (with zero cutoff!), `counterexampleInterval n` contains either `≥ s` consecutive values
`s^2 + r` (`r ∈ Ioc (p_n - s^2) (2 * s)` when `p_n ≤ s * (s + 1)`) or `s + 2` consecutive values `(s + 1)^2 + r`
(`r ∈ Icc 1 (s + 2)` when `s * (s + 1) < p_n`). -/
theorem oppermann_norm_block_subset_counterexampleInterval (n : ℕ) :
    let p := nthPrime n
    let s := Nat.sqrt p
    (p ≤ s * (s + 1) →
      ∀ r ∈ Finset.Ioc (p - s ^ 2) (2 * s), s ^ 2 + r ∈ counterexampleInterval n) ∧
    (s * (s + 1) < p →
      ∀ r ∈ Finset.Icc 1 (s + 2), (s + 1) ^ 2 + r ∈ counterexampleInterval n) := by
  intro p s
  constructor
  · intro _ r hr
    rw [Finset.mem_Ioc] at hr
    rw [counterexampleInterval, Finset.mem_Ioc]
    have hs_sq : s ^ 2 ≤ p := Nat.sqrt_le' p
    have hlt_sq : p < s ^ 2 + r := by omega
    have hr_le : s ^ 2 + r ≤ (s + 1) ^ 2 := by
      have : r ≤ 2 * s := hr.2
      nlinarith
    have hs_real : (s : ℝ) ≤ Real.sqrt (p : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      exact_mod_cast hs_sq
    have hsq_real : (((s + 1) ^ 2 : ℕ) : ℝ) ≤ (Real.sqrt (p : ℝ) + 1) ^ 2 := by
      have hlin : (s : ℝ) + 1 ≤ Real.sqrt (p : ℝ) + 1 := by linarith
      push_cast
      nlinarith [Real.sqrt_nonneg (p : ℝ)]
    have hsq_le_U : (s + 1) ^ 2 ≤ counterexampleUpper n := by
      rw [counterexampleUpper]
      exact Nat.le_floor hsq_real
    exact ⟨hlt_sq, le_trans hr_le hsq_le_U⟩
  · intro hp_gt r hr
    rw [Finset.mem_Icc] at hr
    rw [counterexampleInterval, Finset.mem_Ioc]
    have hp_lt_succ : p < (s + 1) ^ 2 := Nat.lt_succ_sqrt' p
    have h1 : p < (s + 1) ^ 2 + r := by omega
    have hsp_le : s ^ 2 + s + 1 ≤ p := by nlinarith
    have h4p : (2 * s + 1) ^ 2 ≤ 4 * p := by nlinarith
    have h2s_real : ((2 * s + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * Real.sqrt (p : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      have : ((2 * s + 1) ^ 2 : ℝ) ≤ (4 * p : ℝ) := by exact_mod_cast h4p
      linarith
    have h2s_le_sqrt : ((2 * s + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
      nlinarith [Real.sqrt_nonneg (p : ℝ)]
    have h2s_le_floor : 2 * s + 1 ≤ ⌊2 * Real.sqrt (p : ℝ)⌋₊ :=
      Nat.le_floor h2s_le_sqrt
    have hU : counterexampleUpper n = p + 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ :=
      counterexampleUpper_eq n
    have h2 : (s + 1) ^ 2 + r ≤ counterexampleUpper n := by
      nlinarith [hr.2]
    exact ⟨h1, h2⟩

/-- **T100.2 (Exact Centered Brahmagupta–Gauss Cofactor Norm Reduction)**:
For any `A : ℕ`, `d ≥ 1`, and `r ≥ 1` with `d ∣ A^2 + r`, centered Euclidean division `A = k * d + u`
(`2 * |u| ≤ d`) yields a positive cofactor multiplier `1 ≤ c` with `4 * d * c ≤ d^2 + 4 * r` and an
integer `v : ℤ` such that `c * ((A^2 + r) / d) = v^2 + r * k^2`. -/
theorem exists_brahmagupta_gauss_cofactor_of_dvd {A d r : ℕ}
    (hd : 1 ≤ d) (hr : 1 ≤ r) (hdvd : d ∣ A ^ 2 + r) :
    ∃ (c : ℕ) (k u v : ℤ),
      1 ≤ c ∧
      (A : ℤ) = k * (d : ℤ) + u ∧
      2 * |u| ≤ (d : ℤ) ∧
      4 * d * c ≤ d ^ 2 + 4 * r ∧
      (c : ℤ) * (((A ^ 2 + r) / d : ℕ) : ℤ) = v ^ 2 + (r : ℤ) * k ^ 2 := by
  set dZ : ℤ := (d : ℤ)
  set AZ : ℤ := (A : ℤ)
  set rZ : ℤ := (r : ℤ)
  have hdZ_pos : 0 < dZ := by dsimp [dZ]; exact_mod_cast hd
  have hrZ_pos : 0 < rZ := by dsimp [rZ]; exact_mod_cast hr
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
  obtain ⟨q, hq⟩ := hdvd
  have hq_eq : q = (A ^ 2 + r) / d := by
    rw [hq, Nat.mul_div_cancel_left _ (by omega)]
  have hAq_Z : AZ ^ 2 + rZ = dZ * (q : ℤ) := by
    dsimp [AZ, rZ, dZ]
    exact_mod_cast hq
  have hdvd_ur : dZ ∣ u ^ 2 + rZ := by
    refine ⟨(q : ℤ) - (k ^ 2 * dZ + 2 * k * u), ?_⟩
    have hsq : AZ ^ 2 = (k * dZ + u) ^ 2 := by rw [hA_eq]
    linarith
  have hdvd_Aur : dZ ∣ AZ * u + rZ := by
    rcases hdvd_ur with ⟨cZ, hcZ⟩
    refine ⟨k * u + cZ, ?_⟩
    calc
      AZ * u + rZ = (k * dZ + u) * u + rZ := by rw [hA_eq]
      _ = k * dZ * u + (u ^ 2 + rZ) := by ring
      _ = k * dZ * u + dZ * cZ := by rw [hcZ]
      _ = dZ * (k * u + cZ) := by ring
  set cZ : ℤ := (u ^ 2 + rZ) / dZ
  set v : ℤ := (AZ * u + rZ) / dZ
  have hcZ_mul : dZ * cZ = u ^ 2 + rZ := Int.mul_ediv_cancel' hdvd_ur
  have hv_mul : dZ * v = AZ * u + rZ := Int.mul_ediv_cancel' hdvd_Aur
  have hcZ_pos : 1 ≤ cZ := by
    have hur : 1 ≤ u ^ 2 + rZ := by nlinarith [sq_nonneg u]
    by_contra hc_le
    have : cZ ≤ 0 := by omega
    nlinarith
  let c : ℕ := cZ.toNat
  have hc_eq : (c : ℤ) = cZ := Int.toNat_of_nonneg (by omega)
  have hc_ge1 : 1 ≤ c := by omega
  have h4dc : 4 * d * c ≤ d ^ 2 + 4 * r := by
    have h4_Z : 4 * dZ * cZ ≤ dZ ^ 2 + 4 * rZ := by
      have hu2 : 4 * u ^ 2 ≤ dZ ^ 2 := by
        have h1 : (2 * |u|) ^ 2 ≤ dZ ^ 2 := by nlinarith [abs_nonneg u]
        rw [mul_pow, sq_abs] at h1
        linarith
      nlinarith
    have h4_Z' : ((4 * d * c : ℕ) : ℤ) ≤ ((d ^ 2 + 4 * r : ℕ) : ℤ) := by
      push_cast
      rw [hc_eq]
      exact h4_Z
    exact Nat.cast_le.mp h4_Z'
  have hnorm : (c : ℤ) * (((A ^ 2 + r) / d : ℕ) : ℤ) = v ^ 2 + rZ * k ^ 2 := by
    rw [← hq_eq, hc_eq]
    have hdZ2_ne : dZ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hdZ_pos)
    apply mul_left_cancel₀ hdZ2_ne
    calc
      dZ ^ 2 * (cZ * (q : ℤ)) = (dZ * cZ) * (dZ * (q : ℤ)) := by ring
      _ = (u ^ 2 + rZ) * (AZ ^ 2 + rZ) := by rw [hcZ_mul, hAq_Z]
      _ = (u ^ 2 + rZ) * ((k * dZ + u) ^ 2 + rZ) := by rw [hA_eq]
      _ = (k * dZ * u + u ^ 2 + rZ) ^ 2 + rZ * dZ ^ 2 * k ^ 2 := by ring
      _ = (AZ * u + rZ) ^ 2 + rZ * dZ ^ 2 * k ^ 2 := by rw [hA_eq]; ring
      _ = (dZ * v) ^ 2 + rZ * dZ ^ 2 * k ^ 2 := by rw [hv_mul]
      _ = dZ ^ 2 * (v ^ 2 + rZ * k ^ 2) := by ring
  exact ⟨c, k, u, v, hc_ge1, hA_eq, hu_bound, h4dc, hnorm⟩

/-- **T100.3 (Endgame Gateway 3S — Oppermann Brahmagupta–Gauss Quadratic-Norm Obstruction)**:
For every `n : ℕ`, if the active Oppermann positive-definite norm block (`A = s` when `p_n ≤ s(s+1)` or
`A = s + 1` when `s(s+1) < p_n`) contains at least one shift `r` admitting no divisor `d ∈ [2, s + 1]`
with a centered Brahmagupta–Gauss cofactor representation `c * ((A^2 + r)/d) = v^2 + r * k^2`, then
`AndricaAt n` holds! -/
theorem andricaAt_of_oppermann_quadratic_norm_obstruction (n : ℕ)
    (h_lower : nthPrime n ≤ Nat.sqrt (nthPrime n) * (Nat.sqrt (nthPrime n) + 1) →
      ∃ r ∈ Finset.Ioc (nthPrime n - (Nat.sqrt (nthPrime n)) ^ 2) (2 * Nat.sqrt (nthPrime n)),
        ∀ d ∈ Finset.Icc 2 (Nat.sqrt (nthPrime n) + 1), d ∣ (Nat.sqrt (nthPrime n)) ^ 2 + r →
          ¬ ∃ (c : ℕ) (k u v : ℤ),
              1 ≤ c ∧
              (Nat.sqrt (nthPrime n) : ℤ) = k * (d : ℤ) + u ∧
              2 * |u| ≤ (d : ℤ) ∧
              4 * d * c ≤ d ^ 2 + 4 * r ∧
              (c : ℤ) * ((((Nat.sqrt (nthPrime n)) ^ 2 + r) / d : ℕ) : ℤ) =
                v ^ 2 + (r : ℤ) * k ^ 2)
    (h_upper : Nat.sqrt (nthPrime n) * (Nat.sqrt (nthPrime n) + 1) < nthPrime n →
      ∃ r ∈ Finset.Icc 1 (Nat.sqrt (nthPrime n) + 2),
        ∀ d ∈ Finset.Icc 2 (Nat.sqrt (nthPrime n) + 1), d ∣ (Nat.sqrt (nthPrime n) + 1) ^ 2 + r →
          ¬ ∃ (c : ℕ) (k u v : ℤ),
              1 ≤ c ∧
              ((Nat.sqrt (nthPrime n) + 1 : ℕ) : ℤ) = k * (d : ℤ) + u ∧
              2 * |u| ≤ (d : ℤ) ∧
              4 * d * c ≤ d ^ 2 + 4 * r ∧
              (c : ℤ) * ((((Nat.sqrt (nthPrime n) + 1) ^ 2 + r) / d : ℕ) : ℤ) =
                v ^ 2 + (r : ℤ) * k ^ 2) :
    AndricaAt n := by
  by_contra hnot
  set p := nthPrime n
  set s := Nat.sqrt p
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hU_lt : counterexampleUpper n < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
  by_cases hp_le : p ≤ s * (s + 1)
  · obtain ⟨r, hr, hr_obst⟩ := h_lower hp_le
    have hr1 : 1 ≤ r := (Finset.mem_Ioc.mp hr).1 |> fun h ↦ by omega
    have hmI : s ^ 2 + r ∈ counterexampleInterval n :=
      (oppermann_norm_block_subset_counterexampleInterval n).1 hp_le r hr
    have hm_not_prime : ¬ Nat.Prime (s ^ 2 + r) :=
      not_prime_of_mem_counterexampleInterval hnot hmI
    have hm_gt_p : p < s ^ 2 + r := (Finset.mem_Ioc.mp hmI).1
    have hm_le_U : s ^ 2 + r ≤ counterexampleUpper n := (Finset.mem_Ioc.mp hmI).2
    let d := (s ^ 2 + r).minFac
    have hd_prime : Nat.Prime d := Nat.minFac_prime (by omega)
    have hd_sq : d ^ 2 ≤ s ^ 2 + r := Nat.minFac_sq_le_self (by omega) hm_not_prime
    have hd_le : d ≤ s + 1 := by
      have : d ^ 2 < (s + 2) ^ 2 := lt_of_le_of_lt (le_trans hd_sq hm_le_U) hU_lt
      nlinarith
    have hd_mem : d ∈ Finset.Icc 2 (s + 1) := Finset.mem_Icc.mpr ⟨hd_prime.two_le, hd_le⟩
    have hd_dvd : d ∣ s ^ 2 + r := Nat.minFac_dvd (s ^ 2 + r)
    exact hr_obst d hd_mem hd_dvd
      (exists_brahmagupta_gauss_cofactor_of_dvd (le_trans (by decide) hd_prime.two_le) hr1 hd_dvd)
  · have hp_gt : s * (s + 1) < p := Nat.lt_of_not_le hp_le
    obtain ⟨r, hr, hr_obst⟩ := h_upper hp_gt
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hmI : (s + 1) ^ 2 + r ∈ counterexampleInterval n :=
      (oppermann_norm_block_subset_counterexampleInterval n).2 hp_gt r hr
    have hm_not_prime : ¬ Nat.Prime ((s + 1) ^ 2 + r) :=
      not_prime_of_mem_counterexampleInterval hnot hmI
    have hm_gt_p : p < (s + 1) ^ 2 + r := (Finset.mem_Ioc.mp hmI).1
    have hm_le_U : (s + 1) ^ 2 + r ≤ counterexampleUpper n := (Finset.mem_Ioc.mp hmI).2
    let d := ((s + 1) ^ 2 + r).minFac
    have hd_prime : Nat.Prime d := Nat.minFac_prime (by omega)
    have hd_sq : d ^ 2 ≤ (s + 1) ^ 2 + r := Nat.minFac_sq_le_self (by omega) hm_not_prime
    have hd_le : d ≤ s + 1 := by
      have : d ^ 2 < (s + 2) ^ 2 := lt_of_le_of_lt (le_trans hd_sq hm_le_U) hU_lt
      nlinarith
    have hd_mem : d ∈ Finset.Icc 2 (s + 1) := Finset.mem_Icc.mpr ⟨hd_prime.two_le, hd_le⟩
    have hd_dvd : d ∣ (s + 1) ^ 2 + r := Nat.minFac_dvd ((s + 1) ^ 2 + r)
    exact hr_obst d hd_mem hd_dvd
      (exists_brahmagupta_gauss_cofactor_of_dvd (le_trans (by decide) hd_prime.two_le) hr1 hd_dvd)

end Andrica
