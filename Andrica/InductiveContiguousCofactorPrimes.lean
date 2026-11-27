import Andrica.MinimalCounterexampleAndContiguity

/-!
# Contiguous Cofactor Macro-Window Coverage, Inductive Prime-Cofactor Guarantee & Archimedean Congruence (`T125`)

Establishes gapless macro-window coverage across contiguous upper-octave divisor blocks `[d₀, d₁]`
above `⌈p_n / H⌉`, pairs it with minimal-counterexample inductive Legendre (`T120.1`) to guarantee
prime-cofactor hits `d * q ∈ counterexampleInterval n`, and proves the division-free Archimedean
quotient-remainder cofactor congruence `(d : ℤ) * q = A^2 + δ`.
-/

namespace Andrica

private lemma mem_biUnion_Ioc_of_contiguous_range {n d₀ m q : ℕ}
    (hd₀ : 1 ≤ d₀) (hge : nthPrime n ≤ d₀ * andricaSpan n)
    (hq : q ∈ Finset.Ioc (nthPrime n / (d₀ + m)) (counterexampleUpper n / d₀)) :
    ∃ d ∈ Finset.Icc d₀ (d₀ + m),
      q ∈ Finset.Ioc (nthPrime n / d) (counterexampleUpper n / d) := by
  induction m generalizing q with
  | zero =>
    refine ⟨d₀, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    simpa using hq
  | succ m ih =>
    have hcontig :
        nthPrime n / (d₀ + m) ≤ counterexampleUpper n / (d₀ + m + 1) :=
      cofactor_window_contiguous_of_mul_ge (n := n) (d := d₀ + m) (by omega)
        (le_trans hge (Nat.mul_le_mul_right _ (by omega)))
    rw [Finset.mem_Ioc] at hq
    by_cases hq_le : q ≤ counterexampleUpper n / (d₀ + m + 1)
    · refine ⟨d₀ + m + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, Finset.mem_Ioc.mpr ⟨hq.1, hq_le⟩⟩
    · have hlt : nthPrime n / (d₀ + m) < q :=
        lt_of_le_of_lt hcontig (Nat.lt_of_not_le hq_le)
      rcases ih (Finset.mem_Ioc.mpr ⟨hlt, hq.2⟩) with ⟨d, hd_mem, hq_mem⟩
      rw [Finset.mem_Icc] at hd_mem
      exact ⟨d, Finset.mem_Icc.mpr ⟨hd_mem.1, by omega⟩, hq_mem⟩

/-- **T125.1 (Gapless Macro-Window Coverage Across `[d₀, d₁]` Above `⌈p_n / H⌉`)**:
Whenever `1 ≤ d₀ ≤ d₁` and `nthPrime n ≤ d₀ * andricaSpan n`, every integer `q ∈ Ioc (p_n / d₁) (U_n / d₀)`
multiplies some `d ∈ Finset.Icc d₀ d₁` into `counterexampleInterval n`. -/
theorem exists_mul_mem_counterexampleInterval_of_contiguous_range {n d₀ d₁ q : ℕ}
    (hd₀ : 1 ≤ d₀) (hd : d₀ ≤ d₁) (hge : nthPrime n ≤ d₀ * andricaSpan n)
    (hq : q ∈ Finset.Ioc (nthPrime n / d₁) (counterexampleUpper n / d₀)) :
    ∃ d ∈ Finset.Icc d₀ d₁, d * q ∈ counterexampleInterval n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  rcases mem_biUnion_Ioc_of_contiguous_range hd₀ hge hq with ⟨d, hd_mem, hqd⟩
  rw [Finset.mem_Ioc] at hqd
  have hd_mem' := Finset.mem_Icc.mp hd_mem
  have hd_pos : 0 < d := by omega
  refine ⟨d, hd_mem, ?_⟩
  rw [counterexampleInterval, Finset.mem_Ioc]
  constructor
  · calc
      nthPrime n < d * (nthPrime n / d + 1) := Nat.lt_mul_div_succ (nthPrime n) hd_pos
      _ ≤ d * q := Nat.mul_le_mul_left d (by omega)
  · have hle : q * d ≤ counterexampleUpper n := (Nat.le_div_iff_mul_le hd_pos).mp hqd.2
    linarith

/-- **T125.2 (Inductive Prime-Cofactor Guarantee on Contiguous Divisor Blocks)**:
Under `∀ k < n, AndricaAt k`, any contiguous block `[d₀, d₁]` above `⌈p_n / H⌉` whose macro-window spans
`(√(p_n / d₁) + 1)^2 ≤ U_n / d₀ ≤ p_n` contains a prime `q` with `d * q ∈ counterexampleInterval n`. -/
theorem exists_prime_cofactor_mem_counterexampleInterval_of_forall_lt_andricaAt {n d₀ d₁ : ℕ}
    (hind : ∀ k < n, AndricaAt k)
    (hd₀ : 1 ≤ d₀) (hd : d₀ ≤ d₁) (hge : nthPrime n ≤ d₀ * andricaSpan n)
    (hlo : 2 ≤ nthPrime n / d₁)
    (hhi : counterexampleUpper n / d₀ ≤ nthPrime n)
    (hspan : (Real.sqrt ((nthPrime n / d₁ : ℕ) : ℝ) + 1) ^ 2 ≤
      ((counterexampleUpper n / d₀ : ℕ) : ℝ)) :
    ∃ q : ℕ, Nat.Prime q ∧ ∃ d ∈ Finset.Icc d₀ d₁, d * q ∈ counterexampleInterval n := by
  set t : ℝ := Real.sqrt ((nthPrime n / d₁ : ℕ) : ℝ)
  have ht_lo : Real.sqrt 2 ≤ t := Real.sqrt_le_sqrt (by exact_mod_cast hlo)
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = ((nthPrime n / d₁ : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have htsq_lt_pn : t ^ 2 < (nthPrime n : ℝ) := by
    calc
      t ^ 2 < (t + 1) ^ 2 := by nlinarith
      _ ≤ ((counterexampleUpper n / d₀ : ℕ) : ℝ) := hspan
      _ ≤ (nthPrime n : ℝ) := by exact_mod_cast hhi
  have ht_hi : t < Real.sqrt (nthPrime n : ℝ) := Real.lt_sqrt_of_sq_lt htsq_lt_pn
  obtain ⟨q, hq_prime, _, hq_lo, hq_hi⟩ :=
    exists_prime_Ioo_sq_of_forall_lt_andricaAt hind ht_lo ht_hi
  have hq_gt : nthPrime n / d₁ < q := by
    rw [htsq] at hq_lo
    exact Nat.cast_lt.mp hq_lo
  have hq_le : q ≤ counterexampleUpper n / d₀ :=
    Nat.cast_le.mp (le_of_lt (lt_of_lt_of_le hq_hi hspan))
  exact ⟨q, hq_prime, exists_mul_mem_counterexampleInterval_of_contiguous_range hd₀ hd hge
    (Finset.mem_Ioc.mpr ⟨hq_gt, hq_le⟩)⟩

/-- **T125.3 (Exact Division-Free Archimedean Quotient-Remainder Cofactor Congruence)**:
For any factorization `(d : ℤ) * q = A^2 + δ` (`d ≠ 0`) and any `k : ℤ`, setting `u := A - k * d` gives
`d ∣ u^2 + δ`, `q = k * (2 * A - k * d) + (u^2 + δ) / d`, and `Int.gcd q k = Int.gcd ((u^2 + δ) / d) k`. -/
theorem archimedean_cofactor_quotient_congruence {A d : ℕ} {q δ k : ℤ}
    (hd : d ≠ 0) (hmul : (d : ℤ) * q = (A : ℤ) ^ 2 + δ) :
    let u : ℤ := (A : ℤ) - k * (d : ℤ)
    (d : ℤ) ∣ (u ^ 2 + δ) ∧
      q = k * (2 * (A : ℤ) - k * (d : ℤ)) + (u ^ 2 + δ) / (d : ℤ) ∧
      Int.gcd q k = Int.gcd ((u ^ 2 + δ) / (d : ℤ)) k := by
  dsimp only
  set u : ℤ := (A : ℤ) - k * (d : ℤ)
  have hid : u ^ 2 + δ = (d : ℤ) * (q - k * (2 * (A : ℤ) - k * (d : ℤ))) := by
    dsimp [u]
    linear_combination -hmul
  have hdvd : (d : ℤ) ∣ (u ^ 2 + δ) := ⟨q - k * (2 * (A : ℤ) - k * (d : ℤ)), hid⟩
  have hd_ne : (d : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hd
  have hdiv_mul : (d : ℤ) * ((u ^ 2 + δ) / (d : ℤ)) = u ^ 2 + δ := Int.mul_ediv_cancel' hdvd
  have hq_eq : q = k * (2 * (A : ℤ) - k * (d : ℤ)) + (u ^ 2 + δ) / (d : ℤ) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination -hdiv_mul - hid
  have hgcd : Int.gcd q k = Int.gcd ((u ^ 2 + δ) / (d : ℤ)) k := by
    apply Nat.dvd_antisymm
    · apply Int.dvd_gcd
      · have hsub : (u ^ 2 + δ) / (d : ℤ) = q - k * (2 * (A : ℤ) - k * (d : ℤ)) := by
          linarith [hq_eq]
        rw [hsub]
        exact dvd_sub (Int.gcd_dvd_left q k) (dvd_mul_of_dvd_left (Int.gcd_dvd_right q k) _)
      · exact Int.gcd_dvd_right q k
    · apply Int.dvd_gcd
      · rw [hq_eq]
        exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_right ((u ^ 2 + δ) / (d : ℤ)) k) _)
          (Int.gcd_dvd_left ((u ^ 2 + δ) / (d : ℤ)) k)
      · exact Int.gcd_dvd_right ((u ^ 2 + δ) / (d : ℤ)) k
  exact ⟨hdvd, hq_eq, hgcd⟩

end Andrica
