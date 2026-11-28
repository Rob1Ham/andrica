import Andrica.TwoWingAllIntegerCanonicalWitness
import Andrica.CubeRootRoughDivisorAnnihilation

/-!
# Task `T147` — Explicit Division-Free `(d, q) ↦ (k, c, w)` Formula & Cube-Root-Rough `1`-to-`1` Witness Bijection

Isolated Neon proof task (`Andrica/Tasks/T147_CubeRoughCanonicalWitnessBijection.lean`).
Read `research/mathlib_kb/INDEX.md`, `research/mathlib_kb/04_discovered_patterns.md`,
`Andrica/TwoWingAllIntegerCanonicalWitness.lean` (`allIntTwoWingWitnessSet`,
`two_mul_card_allIntTwoWingWitnessSet_add_two_eq`, `prime_iff_allIntTwoWingWitnessSet_eq_empty`), and
`Andrica/CubeRootRoughDivisorAnnihilation.lean` (`card_divisors_eq_four_of_cube_gt_of_not_prime_of_ne_sq`) first!

Combines `T114` (`TwoWingAllIntegerCanonicalWitness`) with `T138` (`CubeRootRoughDivisorAnnihilation`)
to prove the exact division-free `(d, q) ↦ (k, c, w)` formula and collapse `allIntTwoWingWitnessSet`
to a strict `0`-or-`1` prime/composite indicator above cube-root roughness (`eliminating the 2 * factor,
Wheel-210, and all τ ≥ 6 multiplicities`):
1. `allIntTwoWingWitness_explicit_of_mul_eq`:
   Explicit closed-form membership `(k, q + k^2 d - 2 A k, q - k^2 d) ∈ allIntTwoWingWitnessSet A δ`.
2. `card_allIntTwoWingWitnessSet_eq_one_of_cube_gt`:
   Every `d`-rough non-prime `m ∈ counterexampleInterval n \ {(s + 1)^2}` (`U_n < d^3`) has **unique**
   canonical witness (`card = 1`).
3. `card_cube_rough_non_sq_eq_primes_add_witnesses`:
   Exact all-`n` (`5 ≤ nthPrime n`) partition `R.card = π(I_n) + ∑_{m ∈ R} |W_all(A, m - A^2)|`.

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma counterexampleInterval_delta_bounds {n m : ℕ}
    (hp5 : 5 ≤ nthPrime n) (hm : m ∈ counterexampleInterval n)
    (hnsq : m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2) :
    let A := Nat.sqrt (nthPrime n) + 1
    let δ : ℤ := (m : ℤ) - (A : ℤ) ^ 2
    3 ≤ A ∧ -(2 * (A : ℤ) - 2) ≤ δ ∧ δ ≤ 2 * (A : ℤ) ∧ δ ≠ 0 := by
  dsimp only
  set p := nthPrime n
  set U := counterexampleUpper n
  set s := Nat.sqrt p
  set A := s + 1
  set δ : ℤ := (m : ℤ) - (A : ℤ) ^ 2
  have hs2 : 2 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hA3 : 3 ≤ A := by omega
  have hp_pr : Nat.Prime p := nthPrime_prime n
  have hs_sq_le : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hp_ne_sq : p ≠ s ^ 2 := by
    intro heq
    have hnot : ¬ Nat.Prime (s * s) := Nat.not_prime_mul (by omega) (by omega)
    rw [← sq, ← heq] at hnot
    exact hnot hp_pr
  have hs_sq1_le : s ^ 2 + 1 ≤ p := by omega
  obtain ⟨_, hp1_lt_A2, _⟩ := succ_sqrt_sq_mem_and_both_halves_nonempty hp5
  have hU_le : U ≤ p + 2 * s + 2 := by
    rcases oppermann_span_and_upper_dichotomy hp5 with ⟨_, _, hU⟩ | ⟨_, _, hU, _⟩
    · have hU' : U = p + 2 * s + 1 := hU
      omega
    · have hU' : U = p + 2 * s + 2 := hU
      omega
  have hU_le_A2 : U ≤ A ^ 2 + 2 * A := by
    have h1 : A ^ 2 = s ^ 2 + 2 * s + 1 := by dsimp [A]; ring
    nlinarith only [hp1_lt_A2, hU_le, h1]
  rw [counterexampleInterval, Finset.mem_Ioc] at hm
  have hδ_lo : -(2 * (A : ℤ) - 2) ≤ δ := by
    have h1 : ((s ^ 2 + 1 : ℕ) : ℤ) ≤ (p : ℤ) := by exact_mod_cast hs_sq1_le
    have hpm : (p : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast hm.1
    have hA_eq : (A : ℤ) = (s : ℤ) + 1 := by omega
    push_cast at h1
    dsimp [δ]
    nlinarith only [h1, hpm, hA_eq]
  have hδ_hi : δ ≤ 2 * (A : ℤ) := by
    have hmU : (m : ℤ) ≤ (U : ℤ) := by exact_mod_cast hm.2
    have hUA : (U : ℤ) ≤ (A : ℤ) ^ 2 + 2 * (A : ℤ) := by exact_mod_cast hU_le_A2
    dsimp [δ]
    linarith only [hmU, hUA]
  have hδ_ne : δ ≠ 0 := by
    intro h0
    apply hnsq
    have hZ : (m : ℤ) = (A : ℤ) ^ 2 := by dsimp [δ] at h0; linarith only [h0]
    have hZ2 : (m : ℤ) = ((A ^ 2 : ℕ) : ℤ) := by push_cast; exact hZ
    exact Nat.cast_injective hZ2
  exact ⟨hA3, hδ_lo, hδ_hi, hδ_ne⟩

/-- **T147.1 (Explicit Division-Free `(d, q) ↦ (k, c, w)` Canonical Witness Formula)**:
For `3 ≤ A`, `δ ∈ [-(2A - 2), 2A] \ {0}`, any proper factorization `d * q = (A^2 + δ).toNat` (`1 < d < q`),
and `k` satisfying `-(d : ℤ) < 2 * (A - k * d) ≤ d`, `(k, q + k^2 d - 2 A k, q - k^2 d)` belongs to
`allIntTwoWingWitnessSet A δ`. -/
theorem allIntTwoWingWitness_explicit_of_mul_eq {A d q k : ℕ} {δ : ℤ}
    (hA : 3 ≤ A) (hδ_lo : -(2 * (A : ℤ) - 2) ≤ δ) (hδ_hi : δ ≤ 2 * (A : ℤ)) (hδ_ne : δ ≠ 0)
    (hd1 : 1 < d) (hdq : d < q) (hmul : d * q = ((A : ℤ) ^ 2 + δ).toNat)
    (hk_lo : -(d : ℤ) < 2 * ((A : ℤ) - (k : ℤ) * (d : ℤ)))
    (hk_hi : 2 * ((A : ℤ) - (k : ℤ) * (d : ℤ)) ≤ (d : ℤ)) :
    (k, (q : ℤ) + (k : ℤ) ^ 2 * (d : ℤ) - 2 * (A : ℤ) * (k : ℤ),
      (q : ℤ) - (k : ℤ) ^ 2 * (d : ℤ)) ∈ allIntTwoWingWitnessSet A δ := by
  have _ := hδ_ne
  set m : ℕ := ((A : ℤ) ^ 2 + δ).toNat
  have hm_ge5_Z : 5 ≤ (A : ℤ) ^ 2 + δ := by
    have hAZ3 : (3 : ℤ) ≤ (A : ℤ) := by exact_mod_cast hA
    nlinarith only [hAZ3, hδ_lo]
  have hm_eq : (m : ℤ) = (A : ℤ) ^ 2 + δ := Int.toNat_of_nonneg (by omega)
  have hd_leA : d ≤ A := by
    by_contra hgt
    have hd_ge : A + 1 ≤ d := by omega
    have hq_ge : A + 2 ≤ q := by omega
    have hm_ge : (A + 1) * (A + 2) ≤ m := by
      rw [← hmul]
      exact Nat.mul_le_mul hd_ge hq_ge
    have hm_ge_Z : ((A : ℤ) + 1) * ((A : ℤ) + 2) ≤ (m : ℤ) := by exact_mod_cast hm_ge
    linarith only [hm_eq, hm_ge_Z, hδ_hi]
  set dZ : ℤ := (d : ℤ)
  set AZ : ℤ := (A : ℤ)
  set kZ : ℤ := (k : ℤ)
  set qZ : ℤ := (q : ℤ)
  set u : ℤ := AZ - kZ * dZ
  have hdZ_ge2 : 2 ≤ dZ := by dsimp [dZ]; exact_mod_cast hd1
  have hdZ_pos : 0 < dZ := by omega
  have hdZ_leAZ : dZ ≤ AZ := by dsimp [dZ, AZ]; exact_mod_cast hd_leA
  have hqZ_gt : dZ < qZ := by dsimp [dZ, qZ]; exact_mod_cast hdq
  have hu_lo : -dZ < 2 * u := hk_lo
  have hu_hi : 2 * u ≤ dZ := hk_hi
  have hk1 : 1 ≤ k := by
    have h2kd_eq : 2 * kZ * dZ = 2 * AZ - 2 * u := by dsimp [u]; ring
    have hAZ3 : (3 : ℤ) ≤ AZ := by dsimp [AZ]; exact_mod_cast hA
    have hkd_pos : 0 < 2 * kZ * dZ := by linarith only [h2kd_eq, hu_hi, hdZ_leAZ, hAZ3]
    by_contra hlt
    have hk0 : k = 0 := by omega
    have hkZ0 : kZ = 0 := by dsimp [kZ]; rw [hk0]; rfl
    rw [hkZ0] at hkd_pos
    norm_num at hkd_pos
  have hk_le : k ≤ A / 2 := by
    have h2kZ_leA : 2 * kZ ≤ AZ := by
      rcases eq_or_lt_of_le (by omega : 2 ≤ d) with hd2 | hd3
      · have hdZ2 : dZ = 2 := by dsimp [dZ]; exact_mod_cast hd2.symm
        dsimp [u] at hu_lo
        rw [hdZ2] at hu_lo
        omega
      · have hdZ3 : 3 ≤ dZ := by dsimp [dZ]; exact_mod_cast hd3
        have hneg2u : -2 * u ≤ dZ - 1 := by omega
        have h2kd : 2 * kZ * dZ ≤ 3 * AZ - 1 := by
          have h2kd_eq : 2 * kZ * dZ = 2 * AZ - 2 * u := by dsimp [u]; ring
          linarith only [h2kd_eq, hneg2u, hdZ_leAZ]
        have hkZ1 : 1 ≤ kZ := by dsimp [kZ]; exact_mod_cast hk1
        have h6k : 6 * kZ ≤ 2 * kZ * dZ := by nlinarith only [hkZ1, hdZ3]
        omega
    have h2kN : 2 * k ≤ A := by
      dsimp [kZ, AZ] at h2kZ_leA
      omega
    omega
  set c : ℤ := qZ + kZ ^ 2 * dZ - 2 * AZ * kZ
  set w : ℤ := qZ - kZ ^ 2 * dZ
  have hm_dq_Z : AZ ^ 2 + δ = dZ * qZ := by
    have hcast : ((d * q : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast hmul
    push_cast at hcast
    rw [hm_eq] at hcast
    dsimp [dZ, qZ, AZ]
    linarith only [hcast]
  have hA_eq : AZ = kZ * dZ + u := by dsimp [u]; ring
  have hc_mul : dZ * c = u ^ 2 + δ := by
    have hsq : AZ ^ 2 = (kZ * dZ + u) ^ 2 := by rw [hA_eq]
    have h1 : dZ * (qZ + kZ ^ 2 * dZ - 2 * AZ * kZ) =
        dZ * qZ + kZ ^ 2 * dZ ^ 2 - 2 * (kZ * dZ + u) * kZ * dZ := by
      rw [hA_eq]
      ring
    dsimp [c]
    rw [h1, ← hm_dq_Z, hsq]
    ring
  have hc_lo_k : -(2 * kZ - 1) ≤ c := by
    have hprod : dZ * (c + 2 * kZ) = (u - 1) ^ 2 + (δ + 2 * AZ - 1) := by
      have hkd : kZ * dZ = AZ - u := by linarith only [hA_eq]
      calc
        dZ * (c + 2 * kZ) = dZ * c + 2 * (kZ * dZ) := by ring
        _ = (u ^ 2 + δ) + 2 * (AZ - u) := by rw [hc_mul, hkd]
        _ = (u - 1) ^ 2 + (δ + 2 * AZ - 1) := by ring
    have hsq_nn : 0 ≤ (u - 1) ^ 2 := sq_nonneg (u - 1)
    have hpos : 1 ≤ dZ * (c + 2 * kZ) := by
      dsimp [AZ] at hprod
      linarith only [hprod, hsq_nn, hδ_lo]
    by_contra hlt
    have hle0 : c + 2 * kZ ≤ 0 := by omega
    have hmul0 : dZ * (c + 2 * kZ) ≤ 0 := by nlinarith only [hdZ_pos, hle0]
    linarith only [hpos, hmul0]
  have hc_lo : -AZ ≤ c := by
    have : 2 * kZ ≤ AZ := by dsimp [kZ, AZ]; omega
    linarith only [hc_lo_k, this]
  have hc_hi : c ≤ AZ := by
    have hu_abs : 2 * |u| ≤ dZ := by
      have h2u : |2 * u| ≤ dZ := abs_le.mpr ⟨by linarith only [hu_lo], hu_hi⟩
      rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at h2u
      exact h2u
    have hu2 : 4 * u ^ 2 ≤ dZ ^ 2 := by
      have h1 : (2 * |u|) ^ 2 ≤ dZ ^ 2 := pow_le_pow_left₀ (by positivity) hu_abs 2
      rw [mul_pow, sq_abs] at h1
      linarith only [h1]
    have h4dc_le : 4 * dZ * c ≤ dZ ^ 2 + 8 * AZ := by
      dsimp [AZ] at hδ_hi ⊢
      linarith only [hc_mul, hu2, hδ_hi]
    have hquad : 0 ≤ (dZ - 2) * (4 * AZ - dZ + 2) := by
      have h1 : 0 ≤ dZ - 2 := by linarith only [hdZ_ge2]
      have h2 : 0 ≤ 4 * AZ - dZ + 2 := by linarith only [hdZ_leAZ, hdZ_ge2]
      nlinarith only [h1, h2]
    have h4dc_lt : 4 * dZ * c < 4 * dZ * (AZ + 1) := by
      have hdiff : 4 * dZ * (AZ + 1) - (dZ ^ 2 + 8 * AZ) = (dZ - 2) * (4 * AZ - dZ + 2) + 4 := by
        ring
      linarith only [h4dc_le, hquad, hdiff]
    by_contra hlt
    have hge : AZ + 1 ≤ c := by omega
    have hmul1 : 4 * dZ * (AZ + 1) ≤ 4 * dZ * c := by nlinarith only [hdZ_pos, hge]
    linarith only [h4dc_lt, hmul1]
  have hw_eq_ku : w = 2 * kZ * u + c := by
    dsimp [w, c]
    rw [hA_eq]
    ring
  have hw_box : -2 * AZ ≤ w ∧ w ≤ 2 * AZ := by
    have hkZ1' : (1 : ℤ) ≤ kZ := by dsimp [kZ]; exact_mod_cast hk1
    have h2k_le : 2 * kZ ≤ AZ := by dsimp [kZ, AZ]; omega
    have hAZ_nn : 0 ≤ AZ := by linarith only [hkZ1', h2k_le]
    by_cases hu : 0 ≤ u
    · have hku_nn : 0 ≤ 2 * kZ * u := by nlinarith only [hkZ1', hu]
      have hku_le : 2 * kZ * u ≤ kZ * dZ := by nlinarith only [hkZ1', hu_hi]
      have hkd_le : kZ * dZ ≤ AZ := by linarith only [hA_eq, hu]
      constructor <;> rw [hw_eq_ku] <;> linarith only [hc_lo, hc_hi, hku_nn, hku_le, hkd_le, hAZ_nn]
    · have hu_neg : u < 0 := lt_of_not_ge hu
      have hku_np : 2 * kZ * u ≤ 0 := by nlinarith only [hkZ1', hu_neg]
      have hneg2u : -2 * u ≤ dZ - 1 := by omega
      have h2ku_lo : -kZ * (dZ - 1) ≤ 2 * kZ * u := by nlinarith only [hkZ1', hneg2u]
      have h2kd_eq : 2 * kZ * dZ = 2 * AZ - 2 * u := by linarith only [hA_eq]
      have h2w_lo : -4 * AZ < 2 * w := by
        have hw2 : 2 * w = 4 * kZ * u + 2 * c := by rw [hw_eq_ku]; ring
        have hc2 : -(4 * kZ - 2) ≤ 2 * c := by linarith only [hc_lo_k]
        have hku2 : -2 * kZ * dZ + 2 * kZ ≤ 4 * kZ * u := by linarith only [h2ku_lo]
        linarith only [hw2, hc2, hku2, h2kd_eq, hneg2u, h2k_le, hdZ_leAZ]
      constructor
      · linarith only [h2w_lo]
      · rw [hw_eq_ku]
        linarith only [hc_hi, hku_np, hAZ_nn]
  set B : ℤ := 2 * AZ * kZ + c
  have hBw_eq : B - w = 2 * kZ ^ 2 * dZ := by dsimp [B, w, c]; ring
  have hBpw : B + w = 2 * qZ := by dsimp [B, w, c]; ring
  have hsq : B ^ 2 - 4 * kZ ^ 2 * (AZ ^ 2 + δ) = w ^ 2 := by
    have h1 : B ^ 2 - w ^ 2 = 4 * kZ ^ 2 * (AZ ^ 2 + δ) := by
      calc
        B ^ 2 - w ^ 2 = (B - w) * (B + w) := by ring
        _ = (2 * kZ ^ 2 * dZ) * (2 * qZ) := by rw [hBw_eq, hBpw]
        _ = 4 * kZ ^ 2 * (dZ * qZ) := by ring
        _ = 4 * kZ ^ 2 * (AZ ^ 2 + δ) := by rw [hm_dq_Z]
    linarith only [h1]
  have hkZ1' : (1 : ℤ) ≤ kZ := by dsimp [kZ]; exact_mod_cast hk1
  have h2k2_pos : 0 < 2 * kZ ^ 2 := by nlinarith only [hkZ1']
  have hBw_gt : 2 * kZ ^ 2 < B - w := by
    rw [hBw_eq]
    nlinarith only [h2k2_pos, hdZ_ge2]
  have hBw_lt : B - w < kZ ^ 2 * (B + w) := by
    rw [hBw_eq, hBpw]
    have : 2 * kZ ^ 2 * dZ < 2 * kZ ^ 2 * qZ := by nlinarith only [h2k2_pos, hqZ_gt]
    linarith only [this]
  have hdvd_Bw : (2 * kZ ^ 2) ∣ (B - w) := ⟨dZ, hBw_eq⟩
  have hmid_eq : 2 * kZ * (w - c) = 2 * kZ ^ 2 * (2 * u) := by
    rw [hw_eq_ku]
    ring
  have hmid_lo : -(B - w) < 2 * kZ * (w - c) := by
    rw [hBw_eq, hmid_eq]
    nlinarith only [h2k2_pos, hu_lo]
  have hmid_hi : 2 * kZ * (w - c) ≤ B - w := by
    rw [hBw_eq, hmid_eq]
    nlinarith only [h2k2_pos, hu_hi]
  rw [allIntTwoWingWitnessSet, Finset.mem_filter, Finset.mem_product,
    Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨⟨⟨hk1, hk_le⟩, ⟨⟨hc_lo, hc_hi⟩, ⟨by linarith only [hw_box.1], by linarith only [hw_box.2]⟩⟩⟩,
    hsq, hBw_gt, hBw_lt, hdvd_Bw, hmid_lo, hmid_hi⟩

/-- **T147.2 (`1`-to-`1` Canonical Witness Collapse Above Cube-Root Roughness)**:
Every non-prime `d`-rough `m ∈ counterexampleInterval n \ {(s + 1)^2}` (`5 ≤ nthPrime n`, `2 ≤ d`, `U_n < d^3`)
has **exactly one** canonical witness in `allIntTwoWingWitnessSet (s + 1) (m - (s + 1)^2)`. -/
theorem card_allIntTwoWingWitnessSet_eq_one_of_cube_gt {n m d : ℕ}
    (hp5 : 5 ≤ nthPrime n) (hm : m ∈ counterexampleInterval n)
    (hd : 2 ≤ d) (hcube : counterexampleUpper n < d ^ 3) (hrough : d ≤ m.minFac)
    (hnp : ¬ m.Prime) (hnsq : m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2) :
    (allIntTwoWingWitnessSet (Nat.sqrt (nthPrime n) + 1)
      ((m : ℤ) - ((Nat.sqrt (nthPrime n) + 1 : ℕ) : ℤ) ^ 2)).card = 1 := by
  set A := Nat.sqrt (nthPrime n) + 1
  set δ : ℤ := (m : ℤ) - (A : ℤ) ^ 2
  obtain ⟨hA3, hδ_lo, hδ_hi, hδ_ne⟩ := counterexampleInterval_delta_bounds hp5 hm hnsq
  have htw :
      2 * (allIntTwoWingWitnessSet A δ).card + 2 = (((A : ℤ) ^ 2 + δ).toNat).divisors.card :=
    two_mul_card_allIntTwoWingWitnessSet_add_two_eq hA3 hδ_lo hδ_hi hδ_ne
  have hm_toNat : ((A : ℤ) ^ 2 + δ).toNat = m := by
    have hsum : (A : ℤ) ^ 2 + δ = (m : ℤ) := by dsimp [δ]; ring
    rw [hsum, Int.toNat_natCast]
  have htau : m.divisors.card = 4 :=
    card_divisors_eq_four_of_cube_gt_of_not_prime_of_ne_sq hm hd hcube hrough hnp hnsq
  rw [hm_toNat, htau] at htw
  have hcard : (allIntTwoWingWitnessSet A δ).card = 1 := by omega
  exact hcard

/-- **T147.3 (Exact Cube-Root Roughness Prime + Witness Partition Without `2 *` or `Wheel-210`)**:
On `R = {m ∈ counterexampleInterval n : d ≤ m.minFac ∧ m ≠ (s + 1)^2}` (`5 ≤ p_n`, `2 ≤ d ≤ p_n`, `U_n < d^3`),
`R.card` equals `π(I_n)` plus the unweighted witness count `∑_{m ∈ R} |W_all(s + 1, m - (s + 1)^2)|`. -/
theorem card_cube_rough_non_sq_eq_primes_add_witnesses {n d : ℕ}
    (hp5 : 5 ≤ nthPrime n) (hd : 2 ≤ d) (hd_le : d ≤ nthPrime n)
    (hcube : counterexampleUpper n < d ^ 3) :
    let A := Nat.sqrt (nthPrime n) + 1
    let R := (counterexampleInterval n).filter (fun m ↦ d ≤ m.minFac ∧ m ≠ A ^ 2)
    R.card = ((counterexampleInterval n).filter Nat.Prime).card +
      ∑ m ∈ R, (allIntTwoWingWitnessSet A ((m : ℤ) - ((A : ℕ) : ℤ) ^ 2)).card := by
  classical
  dsimp only
  set A := Nat.sqrt (nthPrime n) + 1
  set I := counterexampleInterval n
  set R := I.filter (fun m ↦ d ≤ m.minFac ∧ m ≠ A ^ 2)
  have hA3 : 3 ≤ A := by
    have hs2 : 2 ≤ Nat.sqrt (nthPrime n) := Nat.le_sqrt.mpr (by omega)
    omega
  have hA2_np : ¬ Nat.Prime (A ^ 2) := by
    rw [sq]
    exact Nat.not_prime_mul (by omega) (by omega)
  have hR_primes : R.filter Nat.Prime = I.filter Nat.Prime := by
    ext m
    simp only [R, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hmI, _⟩, hmP⟩
      exact ⟨hmI, hmP⟩
    · rintro ⟨hmI, hmP⟩
      have hmI' := Finset.mem_Ioc.mp hmI
      have hmin : m.minFac = m := hmP.minFac_eq
      have hne : m ≠ A ^ 2 := fun heq ↦ hA2_np (heq ▸ hmP)
      exact ⟨⟨hmI, by omega, hne⟩, hmP⟩
  have hsum_split :
      (∑ m ∈ R, (allIntTwoWingWitnessSet A ((m : ℤ) - (A : ℤ) ^ 2)).card) =
        (∑ m ∈ R.filter Nat.Prime, (allIntTwoWingWitnessSet A ((m : ℤ) - (A : ℤ) ^ 2)).card) +
          ∑ m ∈ R.filter (fun m ↦ ¬ m.Prime),
            (allIntTwoWingWitnessSet A ((m : ℤ) - (A : ℤ) ^ 2)).card :=
    (Finset.sum_filter_add_sum_filter_not R Nat.Prime _).symm
  have hprimes_zero :
      (∑ m ∈ R.filter Nat.Prime, (allIntTwoWingWitnessSet A ((m : ℤ) - (A : ℤ) ^ 2)).card) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    simp only [R, Finset.mem_filter] at hm
    rcases hm with ⟨⟨hmI, _, hnsq⟩, hmP⟩
    obtain ⟨_, hδ_lo, hδ_hi, hδ_ne⟩ := counterexampleInterval_delta_bounds hp5 hmI hnsq
    have hm_toNat : ((A : ℤ) ^ 2 + ((m : ℤ) - (A : ℤ) ^ 2)).toNat = m := by
      have hsum : (A : ℤ) ^ 2 + ((m : ℤ) - (A : ℤ) ^ 2) = (m : ℤ) := by ring
      rw [hsum, Int.toNat_natCast]
    have hempty : allIntTwoWingWitnessSet A ((m : ℤ) - (A : ℤ) ^ 2) = ∅ := by
      rw [← prime_iff_allIntTwoWingWitnessSet_eq_empty hA3 hδ_lo hδ_hi hδ_ne, hm_toNat]
      exact hmP
    rw [hempty, Finset.card_empty]
  have hcomp_card :
      (∑ m ∈ R.filter (fun m ↦ ¬ m.Prime),
          (allIntTwoWingWitnessSet A ((m : ℤ) - (A : ℤ) ^ 2)).card) =
        (R.filter (fun m ↦ ¬ m.Prime)).card := by
    have hterm :
        ∀ m ∈ R.filter (fun m ↦ ¬ m.Prime),
          (allIntTwoWingWitnessSet A ((m : ℤ) - (A : ℤ) ^ 2)).card = 1 := by
      intro m hm
      simp only [R, Finset.mem_filter] at hm
      rcases hm with ⟨⟨hmI, hrough, hnsq⟩, hnp⟩
      exact card_allIntTwoWingWitnessSet_eq_one_of_cube_gt hp5 hmI hd hcube hrough hnp hnsq
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard_split :
      (R.filter Nat.Prime).card + (R.filter (fun m ↦ ¬ m.Prime)).card = R.card :=
    Finset.card_filter_add_card_filter_not (s := R) Nat.Prime
  rw [hsum_split, hprimes_zero, zero_add, hcomp_card, ← hR_primes, hcard_split]

end Andrica
