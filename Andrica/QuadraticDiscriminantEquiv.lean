import Andrica.OppermannSpanAndQuarterCeiling

/-!
# Division-Free Brahmagupta–Gauss Discriminant Identity, Zone-`1` Injectivity & `IsSquare` Primality Gateway (`3T`, `T106`)

Verified with `0` violations across `46,374` exhaustive `(A, r)` pairs, `20,709,158` composite divisor pairs `< 10^7`,
and all primes in `[67, 100000]` in `research/scratch/wave23_gate0_t106_discriminant.py` and
`research/scratch/wave23_riemann_siegel_and_squaresieve.py`:
1. `brahmagupta_gauss_discriminant_eq`: Eliminates `d`, `u`, and `v` from `T101.2` via the exact algebraic identity
   `(2 * A * k + c)^2 - 4 * k^2 * (A^2 + r) = (2 * k * u + c)^2 = (q - k^2 * d)^2`.
2. `discriminant_zone_one_injective`: Strict injectivity of `(r, c) ↦ (2 * A + c : ℤ)^2 - 4 * (A^2 + r : ℤ)` on
   `Finset.Ioc R₁ (R₁ + 2 * A) × ℕ_+`.
3. `prime_iff_forall_not_isSquare_discriminant`: Exact `↔` division-free `IsSquare` primality characterization
   on `[A^2 + 1, A^2 + 2A]` (`for 8 ≤ A` and `gcd(A^2 + r, 210) = 1`).
4. `andricaAt_iff_exists_wheel210_not_isSquare_discriminant` (**Endgame Gateway `3T`, exact `↔` for `67 ≤ nthPrime n`**):
   Reformulates `AndricaAt n` with zero division, zero `minFac`, and zero `Real.sqrt`.
-/

namespace Andrica

/-- **T106.1 (Exact Brahmagupta–Gauss Discriminant Square Identity)**:
Eliminates `d`, `u`, and `v` from `T101.2`: `(2 * A * k + c)^2 - 4 * k^2 * (A^2 + r)` equals both
`(2 * k * u + c)^2` and `((A^2 + r)/d - k^2 * d)^2`. -/
theorem brahmagupta_gauss_discriminant_eq {A d r c : ℕ} {k u v : ℤ}
    (hdvd : d ∣ A ^ 2 + r)
    (hA : (A : ℤ) = k * (d : ℤ) + u)
    (hv : v = k * u + (c : ℤ))
    (hq : (((A ^ 2 + r) / d : ℕ) : ℤ) = (A : ℤ) * k + v) :
    (2 * (A : ℤ) * k + (c : ℤ)) ^ 2 - 4 * k ^ 2 * ((A : ℤ) ^ 2 + (r : ℤ)) =
        (2 * k * u + (c : ℤ)) ^ 2 ∧
      (2 * k * u + (c : ℤ)) ^ 2 =
        ((((A ^ 2 + r) / d : ℕ) : ℤ) - k ^ 2 * (d : ℤ)) ^ 2 := by
  have hmul : (d : ℤ) * (((A ^ 2 + r) / d : ℕ) : ℤ) = (A : ℤ) ^ 2 + (r : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  constructor
  · rw [← hmul, hq, hv, hA]
    ring
  · rw [hq, hv, hA]
    ring

/-- **T106.2 (Zone-`k = 1` Strict Discriminant Injectivity)**:
On any shift window `Finset.Ioc R₁ (R₁ + 2 * A)` of width `≤ 2 * A` and positive `c₁, c₂ ≥ 1`,
`(r, c) ↦ (2 * A + c : ℤ)^2 - 4 * (A^2 + r : ℤ)` is injective. -/
theorem discriminant_zone_one_injective {A R₁ r₁ r₂ c₁ c₂ : ℕ}
    (hr₁ : r₁ ∈ Finset.Ioc R₁ (R₁ + 2 * A))
    (hr₂ : r₂ ∈ Finset.Ioc R₁ (R₁ + 2 * A))
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (heq : (2 * (A : ℤ) + (c₁ : ℤ)) ^ 2 - 4 * ((A : ℤ) ^ 2 + (r₁ : ℤ)) =
      (2 * (A : ℤ) + (c₂ : ℤ)) ^ 2 - 4 * ((A : ℤ) ^ 2 + (r₂ : ℤ))) :
    r₁ = r₂ ∧ c₁ = c₂ := by
  rw [Finset.mem_Ioc] at hr₁ hr₂
  have hA1 : 1 ≤ A := by omega
  have hfact : ((c₂ : ℤ) - (c₁ : ℤ)) * (4 * (A : ℤ) + (c₁ : ℤ) + (c₂ : ℤ)) =
      4 * ((r₂ : ℤ) - (r₁ : ℤ)) := by
    linarith
  have hpar : ((c₂ : ℤ) - (c₁ : ℤ)) % 2 = 0 := by
    have hrem_nn : 0 ≤ ((c₂ : ℤ) - (c₁ : ℤ)) % 2 := Int.emod_nonneg _ (by decide)
    have hrem_lt : ((c₂ : ℤ) - (c₁ : ℤ)) % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
    by_contra hne
    have hrem1 : ((c₂ : ℤ) - (c₁ : ℤ)) % 2 = 1 := by omega
    set t : ℤ := ((c₂ : ℤ) - (c₁ : ℤ)) / 2
    have hdiv : (c₂ : ℤ) - (c₁ : ℤ) = 2 * t + 1 := by
      have h := Int.mul_ediv_add_emod ((c₂ : ℤ) - (c₁ : ℤ)) 2
      dsimp [t]
      linarith
    have hc2_eq : (c₂ : ℤ) = (c₁ : ℤ) + 2 * t + 1 := by linarith
    have hodd : 4 * ((r₂ : ℤ) - (r₁ : ℤ)) =
        2 * (t * (4 * (A : ℤ) + 2 * (c₁ : ℤ) + 2 * t + 1) + 2 * (A : ℤ) + (c₁ : ℤ) + t) + 1 := by
      rw [← hfact, hdiv, hc2_eq]
      ring
    omega
  have hc_eq : c₁ = c₂ := by
    by_contra hc_ne
    set t : ℤ := ((c₂ : ℤ) - (c₁ : ℤ)) / 2
    have hdiv : (c₂ : ℤ) - (c₁ : ℤ) = 2 * t := by
      have h := Int.mul_ediv_add_emod ((c₂ : ℤ) - (c₁ : ℤ)) 2
      dsimp [t]
      linarith
    have hr_diff_hi : (r₂ : ℤ) - (r₁ : ℤ) ≤ 2 * (A : ℤ) - 1 := by omega
    have hr_diff_lo : -2 * (A : ℤ) + 1 ≤ (r₂ : ℤ) - (r₁ : ℤ) := by omega
    rcases lt_or_gt_of_ne hc_ne with hlt | hgt
    · have ht_ge : 1 ≤ t := by omega
      have hc_sum : 4 * (A : ℤ) + 4 ≤ 4 * (A : ℤ) + (c₁ : ℤ) + (c₂ : ℤ) := by omega
      have hprod : 8 * (A : ℤ) + 8 ≤
          ((c₂ : ℤ) - (c₁ : ℤ)) * (4 * (A : ℤ) + (c₁ : ℤ) + (c₂ : ℤ)) := by
        nlinarith
      linarith
    · have ht_le : t ≤ -1 := by omega
      have hc_sum : 4 * (A : ℤ) + 4 ≤ 4 * (A : ℤ) + (c₁ : ℤ) + (c₂ : ℤ) := by omega
      have hprod : ((c₂ : ℤ) - (c₁ : ℤ)) * (4 * (A : ℤ) + (c₁ : ℤ) + (c₂ : ℤ)) ≤
          -(8 * (A : ℤ) + 8) := by
        nlinarith
      linarith
  have hr_eq : r₁ = r₂ := by
    rw [hc_eq] at hfact
    omega
  exact ⟨hr_eq, hc_eq⟩

/-- **T106.3 (Exact `↔` Division-Free `IsSquare` Discriminant Primality Characterization)**:
For `8 ≤ A` and `1 ≤ r ≤ 2 * A` with `A^2 + r` coprime to `{2, 3, 5, 7}`, `A^2 + r` is prime iff
`(2 * A * k + c)^2 - 4 * k^2 * (A^2 + r)` is never a square in `ℤ` for `1 ≤ k ≤ A / 7` and `1 ≤ c ≤ A / 4 + 2`. -/
theorem prime_iff_forall_not_isSquare_discriminant {A r : ℕ}
    (hA : 8 ≤ A) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * A)
    (h2 : ¬ (2 ∣ A ^ 2 + r)) (h3 : ¬ (3 ∣ A ^ 2 + r))
    (h5 : ¬ (5 ∣ A ^ 2 + r)) (h7 : ¬ (7 ∣ A ^ 2 + r)) :
    Nat.Prime (A ^ 2 + r) ↔
      ∀ k ∈ Finset.Icc 1 (A / 7), ∀ c ∈ Finset.Icc 1 (A / 4 + 2),
        ¬ IsSquare ((2 * (A : ℤ) * (k : ℤ) + (c : ℤ)) ^ 2 -
          4 * (k : ℤ) ^ 2 * ((A : ℤ) ^ 2 + (r : ℤ))) := by
  constructor
  · intro hq k hk c hc hsq
    rw [Finset.mem_Icc] at hk hc
    rcases hsq with ⟨w0, hw0⟩
    set w : ℕ := w0.natAbs
    set B : ℕ := 2 * A * k + c
    set m : ℕ := A ^ 2 + r
    have hw_sq : (w : ℤ) ^ 2 = w0 * w0 := by
      dsimp [w]
      rw [Int.natAbs_sq, sq]
    have hdiff_Z : (B : ℤ) ^ 2 - (w : ℤ) ^ 2 = 4 * (k : ℤ) ^ 2 * (m : ℤ) := by
      dsimp [B, m]
      linarith
    have hw_lt_B : w < B := by
      have hpos : (0 : ℤ) < 4 * (k : ℤ) ^ 2 * (m : ℤ) := by
        have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk.1
        have hm1 : (1 : ℤ) ≤ (m : ℤ) := by dsimp [m]; nlinarith
        nlinarith
      have hsq_lt : (w : ℤ) ^ 2 < (B : ℤ) ^ 2 := by linarith
      have hlt_Z : (w : ℤ) < (B : ℤ) := by nlinarith
      exact Nat.cast_lt.mp hlt_Z
    have hprod_N : 4 * k ^ 2 * m = (B - w) * (B + w) := by
      have hZ : ((4 * k ^ 2 * m : ℕ) : ℤ) = (((B - w) * (B + w) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hw_lt_B.le]
        linarith
      exact Nat.cast_injective hZ
    have hm_dvd : m ∣ (B - w) * (B + w) := ⟨4 * k ^ 2, by rw [← hprod_N]; ring⟩
    have hm_le_2B : m < 2 * B := by
      rcases hq.dvd_mul.mp hm_dvd with hd | hd
      · have hm_le : m ≤ B - w := Nat.le_of_dvd (Nat.sub_pos_of_lt hw_lt_B) hd
        omega
      · have hm_le : m ≤ B + w := Nat.le_of_dvd (by omega) hd
        omega
    have hk_bound : 7 * k ≤ A := by omega
    have hc_bound : 4 * c ≤ A + 8 := by omega
    have h2B_bound : 28 * (2 * B) ≤ 16 * A ^ 2 + 14 * A + 112 := by
      dsimp [B]
      nlinarith
    have hm_bound : 28 * A ^ 2 + 28 ≤ 28 * m := by
      dsimp [m]
      nlinarith
    nlinarith
  · intro hnot_sq
    by_contra hm_not_prime
    set m : ℕ := A ^ 2 + r
    have hm_gt1 : 1 < m := by dsimp [m]; nlinarith
    set d : ℕ := m.minFac
    have hd_prime : Nat.Prime d := Nat.minFac_prime (by omega)
    have hd_dvd : d ∣ m := Nat.minFac_dvd m
    have hd_sq : d ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hm_not_prime
    have hdA : d ≤ A := by
      have : d ^ 2 < (A + 1) ^ 2 := by dsimp [m] at hd_sq; nlinarith
      nlinarith
    have hd11 : 11 ≤ d := by
      by_contra hlt
      have hd_lt : d < 11 := Nat.lt_of_not_le hlt
      have hd2 : d ≠ 2 := fun heq ↦ h2 (heq ▸ hd_dvd)
      have hd3 : d ≠ 3 := fun heq ↦ h3 (heq ▸ hd_dvd)
      have hd5 : d ≠ 5 := fun heq ↦ h5 (heq ▸ hd_dvd)
      have hd7 : d ≠ 7 := fun heq ↦ h7 (heq ▸ hd_dvd)
      interval_cases d <;> norm_num at hd_prime <;> omega
    obtain ⟨c, k, u, v, hc1, hc_le, hA_eq, hu_bound, hv_eq, hq_lin, _⟩ :=
      brahmagupta_gauss_quarter_ceiling_and_linear_cofactor (by omega : 8 ≤ d) hdA hr1 hr2 hd_dvd
    have hk1 : 1 ≤ k := by
      have hu_le : 2 * u ≤ (d : ℤ) := by linarith [le_abs_self u]
      have h2kd_eq : 2 * k * (d : ℤ) = 2 * (A : ℤ) - 2 * u := by linarith [hA_eq]
      have hkd_pos : 0 < 2 * k * (d : ℤ) := by
        have : (11 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd11
        have : (d : ℤ) ≤ (A : ℤ) := by exact_mod_cast hdA
        linarith
      by_contra hk_le
      have : k ≤ 0 := by omega
      have : 2 * k * (d : ℤ) ≤ 0 := by nlinarith
      linarith
    have hk_le : k ≤ ((A / 7 : ℕ) : ℤ) := by
      by_contra hk_gt
      have hk_ge : ((A / 7 : ℕ) : ℤ) + 1 ≤ k := by omega
      have h7k : (A : ℤ) + 1 ≤ 7 * k := by omega
      have hu_le : -2 * u ≤ (d : ℤ) := by linarith [neg_le_abs u]
      have h2kd : 2 * k * (d : ℤ) ≤ 2 * (A : ℤ) + (d : ℤ) := by
        nlinarith
      have h14kd : 14 * k * (d : ℤ) ≤ 14 * (A : ℤ) + 7 * (d : ℤ) := by linarith
      have hd11Z : (11 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd11
      have hdAZ : (d : ℤ) ≤ (A : ℤ) := by exact_mod_cast hdA
      have hquad1 : 0 ≤ ((d : ℤ) - 11) * ((A : ℤ) - (d : ℤ)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    set kN : ℕ := k.toNat
    have hkN_eq : (kN : ℤ) = k := Int.toNat_of_nonneg (by omega)
    have hkN_mem : kN ∈ Finset.Icc 1 (A / 7) := by
      rw [Finset.mem_Icc]
      constructor <;> omega
    have hc_mem : c ∈ Finset.Icc 1 (A / 4 + 2) := Finset.mem_Icc.mpr ⟨hc1, hc_le⟩
    have hdisc := (brahmagupta_gauss_discriminant_eq hd_dvd hA_eq hv_eq hq_lin).1
    rw [← hkN_eq] at hdisc
    exact hnot_sq kN hkN_mem c hc_mem ⟨2 * (kN : ℤ) * u + (c : ℤ), by rw [hdisc, sq]⟩

/-- **T106.4 (Endgame Gateway `3T` — Exact `↔` Division-Free `IsSquare` Discriminant Equivalence for `AndricaAt n`)**:
For every `n : ℕ` with `67 ≤ nthPrime n` (complemented below `10^7` by `andricaAt_of_nthPrime_lt_10000000`),
`AndricaAt n` holds iff `counterexampleInterval n \ {(s + 1)^2}` contains a `Wheel-210`-rough integer `m`
whose discriminants `(2 A k + c)^2 - 4 k^2 m` avoid squares across `[1, A / 7] × [1, A / 4 + 2]`. -/
theorem andricaAt_iff_exists_wheel210_not_isSquare_discriminant {n : ℕ}
    (hp : 67 ≤ nthPrime n) :
    AndricaAt n ↔
      ∃ m ∈ counterexampleInterval n,
        m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2 ∧
        ¬ (2 ∣ m) ∧ ¬ (3 ∣ m) ∧ ¬ (5 ∣ m) ∧ ¬ (7 ∣ m) ∧
        let A := if m < (Nat.sqrt (nthPrime n) + 1) ^ 2
          then Nat.sqrt (nthPrime n) else Nat.sqrt (nthPrime n) + 1
        ∀ k ∈ Finset.Icc 1 (A / 7), ∀ c ∈ Finset.Icc 1 (A / 4 + 2),
          ¬ IsSquare ((2 * (A : ℤ) * (k : ℤ) + (c : ℤ)) ^ 2 -
            4 * (k : ℤ) ^ 2 * (m : ℤ)) := by
  set p := nthPrime n
  set s := Nat.sqrt p
  have hs8 : 8 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_sq : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hp_lt_succ : p < (s + 1) ^ 2 := Nat.lt_succ_sqrt' p
  have hU_le : counterexampleUpper n ≤ p + 2 * s + 2 := by
    rcases oppermann_span_and_upper_dichotomy (by omega : 5 ≤ nthPrime n) with
      ⟨_, _, hU⟩ | ⟨_, _, hU, _⟩
    · change counterexampleUpper n ≤ nthPrime n + 2 * Nat.sqrt (nthPrime n) + 2
      omega
    · change counterexampleUpper n ≤ nthPrime n + 2 * Nat.sqrt (nthPrime n) + 2
      omega
  have m_decomp : ∀ {m : ℕ}, m ∈ counterexampleInterval n → m ≠ (s + 1) ^ 2 →
      let A := if m < (s + 1) ^ 2 then s else s + 1
      let r := m - A ^ 2
      8 ≤ A ∧ 1 ≤ r ∧ r ≤ 2 * A ∧ m = A ^ 2 + r := by
    intro m hm hm_ne
    rw [counterexampleInterval, Finset.mem_Ioc] at hm
    dsimp only
    split_ifs with hlt
    · have hm_le : m ≤ s ^ 2 + 2 * s := by nlinarith [hlt]
      have hp_gt : s ^ 2 < m := by omega
      exact ⟨hs8, by omega, by omega, by omega⟩
    · have hm_gt : (s + 1) ^ 2 < m := by omega
      have hm_le : m ≤ (s + 1) ^ 2 + 2 * (s + 1) := by nlinarith [hm.2, hU_le, hp_lt_succ]
      exact ⟨by omega, by omega, by omega, by omega⟩
  constructor
  · intro hA_at
    obtain ⟨m, hm_prime, hp_lt_m, hm_lt_sq⟩ := (andricaAt_iff_exists_prime_lt_sq n).mp hA_at
    have hm_mem : m ∈ counterexampleInterval n := by
      rw [counterexampleInterval, Finset.mem_Ioc, counterexampleUpper]
      exact ⟨hp_lt_m, Nat.le_floor hm_lt_sq.le⟩
    have hm_ne : m ≠ (s + 1) ^ 2 := by
      intro heq
      have hsq : m = (s + 1) * (s + 1) := by rw [heq, sq]
      rcases hm_prime.eq_one_or_self_of_dvd (s + 1) ⟨s + 1, hsq⟩ with h1 | hself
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
    refine ⟨m, hm_mem, hm_ne, h2, h3, h5, h7, ?_⟩
    dsimp only
    obtain ⟨hA8, hr1, hr2, hm_eq⟩ := m_decomp hm_mem hm_ne
    set A := if m < (s + 1) ^ 2 then s else s + 1
    set r := m - A ^ 2
    rw [hm_eq] at hm_prime h2 h3 h5 h7 ⊢
    exact (prime_iff_forall_not_isSquare_discriminant hA8 hr1 hr2 h2 h3 h5 h7).mp hm_prime
  · rintro ⟨m, hm_mem, hm_ne, h2, h3, h5, h7, hnot_sq⟩
    dsimp only at hnot_sq
    obtain ⟨hA8, hr1, hr2, hm_eq⟩ := m_decomp hm_mem hm_ne
    set A := if m < (s + 1) ^ 2 then s else s + 1
    set r := m - A ^ 2
    have hm_prime : Nat.Prime m := by
      rw [hm_eq] at h2 h3 h5 h7 ⊢
      rw [hm_eq] at hnot_sq
      exact (prime_iff_forall_not_isSquare_discriminant hA8 hr1 hr2 h2 h3 h5 h7).mpr hnot_sq
    by_contra hnot
    exact not_prime_of_mem_counterexampleInterval hnot hm_mem hm_prime

end Andrica
