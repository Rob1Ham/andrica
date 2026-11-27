import Andrica.OppermannQuadraticNormGateway

/-!
# Task `T101` — Radical-Free Exact `andricaSpan` / `counterexampleUpper` Oppermann Formula & Quarter-Ceiling Linear Brahmagupta–Gauss Coupling

Isolated Neon proof task (`Andrica/Tasks/T101_OppermannSpanAndQuarterCeiling.lean`).
Read `Andrica/OppermannQuadraticNormGateway.lean` (`T100`) and `Andrica/Counterexample.lean`
(`counterexampleUpper_eq`, `andricaSpan`) first!

Verified with **`0` violations across all `664,578` primes `5 ≤ p_n < 10^7` and `106,521,885` divisor pairs**
in `research/scratch/wave22_quadratic_norm_and_harman.py`:
1. `oppermann_span_and_upper_dichotomy`: Eliminates `Real.sqrt` and `Nat.floor` from `andricaSpan n` and
   `counterexampleUpper n` for **every** `n` with `5 ≤ nthPrime n` (`s := Nat.sqrt p_n`):
   - Either `p_n < s * (s + 1)`, `andricaSpan n = 2 * s + 1`, and `counterexampleUpper n = p_n + 2 * s + 1`;
   - Or `s * (s + 1) < p_n`, `andricaSpan n = 2 * s + 2`, `counterexampleUpper n = p_n + 2 * s + 2`, and
     `(s + 1)^2 + r ∈ counterexampleInterval n` for all `r ∈ Finset.Icc 1 (p_n - s^2 + 1)`!
2. `brahmagupta_gauss_quarter_ceiling_and_linear_cofactor`: For all `8 ≤ d ≤ A` and `1 ≤ r ≤ 2 * A` with `d ∣ A^2 + r`,
   proves the uniform `d`-independent ceiling **`1 ≤ c ≤ A / 4 + 2`** AND the exact linear archimedean coupling
   **`v = k * u + c`** and **`(A^2 + r) / d = A * k + v`** alongside `c * ((A^2 + r) / d) = v^2 + r * k^2`!
   (Crucial anti-CRT coupling: `Explorer W22-1` proved uncoupled `CRT-Square` satisfies `c ≤ A/4 + 2` at `Y ~ 10^{46.5}`,
   whereas true `I_n` satisfies `(A^2 + r) / d = A * k + v` with small `k = round(A / d)`!)

3-Line Proof Tricks:
1. **`oppermann_span_and_upper_dichotomy`**:
   - Since `5 ≤ p`, `2 ≤ s := Nat.sqrt p` (`Nat.le_sqrt.mpr`). Also `p` is prime (`nthPrime_prime n`), so `p ≠ s * (s + 1)`
     (`if p = s * (s + 1) with s ≥ 2, Nat.Prime.eq_one_or_self_of_dvd gives contradiction`!).
   - If `p < s * (s + 1)`: `s ^ 2 ≤ p ≤ s ^ 2 + s - 1`. Then `(2 * s) ^ 2 ≤ 4 * p` and `4 * p ≤ 4 * s ^ 2 + 4 * s - 4 < (2 * s + 1) ^ 2`!
     In `ℝ`, `2 * (s : ℝ) ≤ 2 * Real.sqrt (p : ℝ) < 2 * (s : ℝ) + 1`, so `⌊2 * Real.sqrt (p : ℝ)⌋₊ = 2 * s` (`Nat.floor_eq_iff`)!
     Then `andricaSpan n = 1 + 2 * s = 2 * s + 1` and `counterexampleUpper n = p + 2 * s + 1` (`counterexampleUpper_eq n`).
   - If `s * (s + 1) < p`: `s ^ 2 + s + 1 ≤ p < (s + 1) ^ 2` (`Nat.lt_succ_sqrt' p`). Then `(2 * s + 1) ^ 2 = 4 * s ^ 2 + 4 * s + 1 < 4 * p < (2 * s + 2) ^ 2`,
     so `⌊2 * Real.sqrt (p : ℝ)⌋₊ = 2 * s + 1`, `andricaSpan n = 2 * s + 2`, and `counterexampleUpper n = p + 2 * s + 2 = (s + 1) ^ 2 + (p - s ^ 2 + 1)`!
2. **`brahmagupta_gauss_quarter_ceiling_and_linear_cofactor`**:
   - Unpack `exists_brahmagupta_gauss_cofactor_of_dvd` (`T100.2`), or construct `(c, k, u, v)` directly as in `T100.2`
     so `d * c = u^2 + r` and `d * v = A * u + r` are immediately in scope!
   - Note `(d - 8 : ℤ) * (A - d : ℤ) ≥ 0` (`8 ≤ d ≤ A`), so `d ^ 2 + 8 * A ≤ d * (A + 8)` (`by nlinarith`)!
     Combine with `4 * d * c ≤ d ^ 2 + 4 * r ≤ d ^ 2 + 8 * A ≤ d * (A + 8)`: cancel `d ≥ 8 > 0` (`nlinarith`) to get
     `4 * c ≤ A + 8`, hence `c ≤ A / 4 + 2` (`by omega`)!
   - For `v = k * u + c`: multiply by `(d : ℤ) ≠ 0`: `d * (k * u + c) = (k * d) * u + d * c = (A - u) * u + (u^2 + r) = A * u + r = d * v`!
   - For `((A^2 + r) / d : ℤ) = A * k + v`: multiply by `(d : ℤ) ≠ 0`: `d * (A * k + v) = A * (k * d) + (A * u + r) = A * (k * d + u) + r = A^2 + r = d * q`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T101.1 (Exact Radical-Free Oppermann `andricaSpan` & `counterexampleUpper` Dichotomy)**:
For every `n : ℕ` with `5 ≤ nthPrime n`, `s := Nat.sqrt (nthPrime n)` splits strictly into
`p_n < s(s+1)` (`andricaSpan n = 2s + 1`, `U_n = p_n + 2s + 1`) or `s(s+1) < p_n`
(`andricaSpan n = 2s + 2`, `U_n = p_n + 2s + 2`, with `(s+1)^2 + r ∈ I_n` for all `1 ≤ r ≤ p_n - s^2 + 1`). -/
theorem oppermann_span_and_upper_dichotomy {n : ℕ} (hp : 5 ≤ nthPrime n) :
    let p := nthPrime n
    let s := Nat.sqrt p
    (p < s * (s + 1) ∧ andricaSpan n = 2 * s + 1 ∧ counterexampleUpper n = p + 2 * s + 1) ∨
    (s * (s + 1) < p ∧ andricaSpan n = 2 * s + 2 ∧ counterexampleUpper n = p + 2 * s + 2 ∧
      ∀ r ∈ Finset.Icc 1 (p - s ^ 2 + 1), (s + 1) ^ 2 + r ∈ counterexampleInterval n) := by
  intro p s
  have hs2 : 2 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hp_prime : Nat.Prime p := nthPrime_prime n
  have hne : p ≠ s * (s + 1) := by
    intro heq
    rcases hp_prime.eq_one_or_self_of_dvd s ⟨s + 1, heq⟩ with h1 | hself
    · omega
    · have : s * (s + 1) = s * 1 := by rw [← heq, hself, mul_one]
      nlinarith
  have hs_sq : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hp_lt_succ : p < (s + 1) ^ 2 := Nat.lt_succ_sqrt' p
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · left
    have h4lo : (2 * s) ^ 2 ≤ 4 * p := by nlinarith
    have h4hi : 4 * p < (2 * s + 1) ^ 2 := by nlinarith
    have hlo : ((2 * s : ℕ) : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
      have hsq : ((2 * s : ℕ) : ℝ) ^ 2 ≤ (2 * Real.sqrt (p : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact_mod_cast h4lo
      push_cast at hsq ⊢
      nlinarith [Real.sqrt_nonneg (p : ℝ)]
    have hhi : 2 * Real.sqrt (p : ℝ) < ((2 * s + 1 : ℕ) : ℝ) := by
      have hsq : (2 * Real.sqrt (p : ℝ)) ^ 2 < ((2 * s + 1 : ℕ) : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact_mod_cast h4hi
      push_cast at hsq ⊢
      nlinarith [Real.sqrt_nonneg (p : ℝ)]
    have hfloor : ⌊2 * Real.sqrt (p : ℝ)⌋₊ = 2 * s := by
      rw [Nat.floor_eq_iff (by positivity)]
      exact ⟨hlo, by push_cast at hhi ⊢; exact hhi⟩
    refine ⟨hlt, ?_, ?_⟩
    · unfold andricaSpan
      rw [hfloor]
      omega
    · rw [counterexampleUpper_eq n, hfloor]
      omega
  · right
    have hsp_le : s ^ 2 + s + 1 ≤ p := by nlinarith
    have h4lo : (2 * s + 1) ^ 2 ≤ 4 * p := by nlinarith
    have h4hi : 4 * p < (2 * s + 2) ^ 2 := by nlinarith
    have hlo : ((2 * s + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
      have hsq : ((2 * s + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * Real.sqrt (p : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact_mod_cast h4lo
      push_cast at hsq ⊢
      nlinarith [Real.sqrt_nonneg (p : ℝ)]
    have hhi : 2 * Real.sqrt (p : ℝ) < ((2 * s + 1 + 1 : ℕ) : ℝ) := by
      have hsq : (2 * Real.sqrt (p : ℝ)) ^ 2 < ((2 * s + 2 : ℕ) : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact_mod_cast h4hi
      push_cast at hsq ⊢
      nlinarith [Real.sqrt_nonneg (p : ℝ)]
    have hfloor : ⌊2 * Real.sqrt (p : ℝ)⌋₊ = 2 * s + 1 := by
      rw [Nat.floor_eq_iff (by positivity)]
      exact ⟨hlo, by push_cast at hhi ⊢; exact hhi⟩
    refine ⟨hgt, ?_, ?_, ?_⟩
    · unfold andricaSpan
      rw [hfloor]
      omega
    · rw [counterexampleUpper_eq n, hfloor]
      omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      rw [counterexampleInterval, Finset.mem_Ioc, counterexampleUpper_eq n, hfloor]
      have hadd : s ^ 2 + (p - s ^ 2) = p := Nat.add_sub_of_le hs_sq
      refine ⟨?_, ?_⟩
      · nlinarith [hr.1]
      · nlinarith [hr.2, hadd]

/-- **T101.2 (Uniform Quarter-Ceiling & Linear Archimedean Cofactor Coupling on Brahmagupta–Gauss)**:
For all `8 ≤ d ≤ A` and `1 ≤ r ≤ 2 * A` with `d ∣ A^2 + r`, centered division `A = k * d + u` (`2 * |u| ≤ d`)
satisfies `1 ≤ c ≤ A / 4 + 2`, `v = k * u + c`, `(A^2 + r) / d = A * k + v`, and
`c * ((A^2 + r) / d) = v^2 + r * k^2`. -/
theorem brahmagupta_gauss_quarter_ceiling_and_linear_cofactor {A d r : ℕ}
    (hd8 : 8 ≤ d) (hdA : d ≤ A) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * A) (hdvd : d ∣ A ^ 2 + r) :
    ∃ (c : ℕ) (k u v : ℤ),
      1 ≤ c ∧
      c ≤ A / 4 + 2 ∧
      (A : ℤ) = k * (d : ℤ) + u ∧
      2 * |u| ≤ (d : ℤ) ∧
      v = k * u + (c : ℤ) ∧
      (((A ^ 2 + r) / d : ℕ) : ℤ) = (A : ℤ) * k + v ∧
      (c : ℤ) * (((A ^ 2 + r) / d : ℕ) : ℤ) = v ^ 2 + (r : ℤ) * k ^ 2 := by
  set dZ : ℤ := (d : ℤ)
  set AZ : ℤ := (A : ℤ)
  set rZ : ℤ := (r : ℤ)
  have hdZ_pos : 0 < dZ := by dsimp [dZ]; exact_mod_cast (by omega : 0 < d)
  have hrZ_pos : 0 < rZ := by dsimp [rZ]; exact_mod_cast hr1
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
  have hc_le_quarter : c ≤ A / 4 + 2 := by
    have h4_Z : 4 * dZ * cZ ≤ dZ ^ 2 + 4 * rZ := by
      have hu2 : 4 * u ^ 2 ≤ dZ ^ 2 := by
        have h1 : (2 * |u|) ^ 2 ≤ dZ ^ 2 := by nlinarith [abs_nonneg u]
        rw [mul_pow, sq_abs] at h1
        linarith
      nlinarith
    have hd8Z : 8 ≤ dZ := by dsimp [dZ]; exact_mod_cast hd8
    have hdAZ : dZ ≤ AZ := by dsimp [dZ, AZ]; exact_mod_cast hdA
    have hr2Z : rZ ≤ 2 * AZ := by dsimp [rZ, AZ]; exact_mod_cast hr2
    have hquad : 0 ≤ (dZ - 8) * (AZ - dZ) := mul_nonneg (by omega) (by omega)
    have h4dc_le : 4 * dZ * cZ ≤ dZ * (AZ + 8) := by nlinarith
    have h4c_le : 4 * cZ ≤ AZ + 8 := by nlinarith
    omega
  have hv_eq : v = k * u + (c : ℤ) := by
    rw [hc_eq]
    apply mul_left_cancel₀ (ne_of_gt hdZ_pos)
    calc
      dZ * v = AZ * u + rZ := hv_mul
      _ = (k * dZ + u) * u + rZ := by rw [hA_eq]
      _ = dZ * (k * u) + (u ^ 2 + rZ) := by ring
      _ = dZ * (k * u) + dZ * cZ := by rw [hcZ_mul]
      _ = dZ * (k * u + cZ) := by ring
  have hq_lin : (((A ^ 2 + r) / d : ℕ) : ℤ) = AZ * k + v := by
    rw [← hq_eq]
    apply mul_left_cancel₀ (ne_of_gt hdZ_pos)
    calc
      dZ * (q : ℤ) = AZ ^ 2 + rZ := hAq_Z.symm
      _ = AZ * (k * dZ + u) + rZ := by rw [hA_eq]; ring
      _ = dZ * (AZ * k) + (AZ * u + rZ) := by ring
      _ = dZ * (AZ * k) + dZ * v := by rw [hv_mul]
      _ = dZ * (AZ * k + v) := by ring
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
  exact ⟨c, k, u, v, hc_ge1, hc_le_quarter, hA_eq, hu_bound, hv_eq, hq_lin, hnorm⟩

end Andrica
