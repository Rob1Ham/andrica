import Andrica.MidpointSagittaGateway

/-!
# Fixed-Width `K`-Bit 2's-Complement Ghost Carry & Symmetric `2M`-Complement Totient Pairs (`T143`)

Establishes three exact discrete/analytic bridges connecting fixed-width binary 2's-complement
reflection (`NOT_K(x) + 1 = 2^K - x`) and local `2M`-complement midpoint reflection to `(P, M, Q, D, h)`:
1. `twosComplement_ghost_carry_and_sagitta_lt`:
   For `1 ≤ n` in a fixed `K`-bit shell (`2^(K - 1) < p_n < p_{n+1} < 2^K`), the `K`-bit 2's-complement
   reflections `P* = (2^K - 1 - P) + 1 = 2^K - P` and `Q* = (2^K - 1 - Q) + 1 = 2^K - Q` preserve odd
   parity (`ghost carry +1 halts at bit 0`), satisfy `Coprime P P*` and `Coprime Q Q*`, preserve the
   half-gap `(P* - Q*) / 2 = D` with `M + M* = 2^K`, satisfy the coupled sagitta equation
   `D^2 = 2 * M* * h* - (h*)^2`, and obey the strict ordering `andricaSagitta n < h*`.
2. `andricaAt_of_halfGap_sq_le_two_pow`:
   Half-register binary carry sufficiency: if `2^(K - 1) < primeMidpoint n` and
   `(primeHalfGap n)^2 ≤ 2^(K - 1)` (`no overflow beyond half-register`), then `AndricaAt n` holds.
3. `midpoint_reflected_coprime_odd_composite_pairs`:
   Symmetric `2M`-complement midpoint reflection: for every `1 ≤ j < primeHalfGap n` with
   `Odd (primeMidpoint n - j)` and `Nat.Coprime j (primeMidpoint n)`, both `M - j` and `M + j` are
   odd composite integers strictly inside `(p_n, p_{n+1})`, pairwise coprime (`Coprime (M - j) (M + j)`)
   and coprime to `2 * M`, and every prime factor of `M^2 - j^2` is strictly `< p_n`.
-/

namespace Andrica

/-- **T143.1 (`K`-Bit 2's-Complement Ghost Carry Reflection & Coupled Sagitta Inequality `h < h*`)**:
Inside any binary shell `2^(K - 1) < p_n < p_{n+1} < 2^K` (`1 ≤ n`), defining `P*` and `Q*` as
`NOT_K + 1` (`(2^K - 1 - x) + 1`, with `+1` the ghost carry) keeps both odd and coprime to `P, Q`,
preserves `D`, sums midpoints to `2^K`, and forces `andricaSagitta n < h*`. -/
theorem twosComplement_ghost_carry_and_sagitta_lt {n K : ℕ} (hn : 1 ≤ n)
    (hlo : 2 ^ (K - 1) < nthPrime n) (hhi : nthPrime (n + 1) < 2 ^ K) :
    let P := nthPrime n
    let Q := nthPrime (n + 1)
    let M := primeMidpoint n
    let D := primeHalfGap n
    let Ps := (2 ^ K - 1 - P) + 1
    let Qs := (2 ^ K - 1 - Q) + 1
    let Ms := 2 ^ K - M
    let hs : ℝ := (Ms : ℝ) - Real.sqrt ((Ps : ℝ) * (Qs : ℝ))
    Ps = 2 ^ K - P ∧
      Qs = 2 ^ K - Q ∧
      Odd Ps ∧ Odd Qs ∧
      Nat.Coprime P Ps ∧ Nat.Coprime Q Qs ∧
      (Ps - Qs) / 2 = D ∧
      M + Ms = 2 ^ K ∧
      (D : ℝ) ^ 2 = 2 * (Ms : ℝ) * hs - hs ^ 2 ∧
      andricaSagitta n < hs := by
  intro P Q M D Ps Qs Ms hs
  have hrel := midpoint_halfGap_and_equal_area_pi_annuli hn
  have hsub : M - D = P := hrel.1
  have hadd : M + D = Q := hrel.2.1
  have hPQ : P * Q = M ^ 2 - D ^ 2 := hrel.2.2.1
  have hP_lt_Q : P < Q := nthPrime_lt_succ n
  have hP_odd : Odd P := odd_nthPrime_of_one_le hn
  have hQ_odd : Odd Q := odd_nthPrime_of_one_le (by omega : 1 ≤ n + 1)
  have hP3 : 3 ≤ P := by
    rcases hP_odd with ⟨a, ha⟩
    have hp2 : 2 ≤ P := two_le_nthPrime n
    omega
  have hK2 : 2 ≤ K := by
    by_contra hltK
    have hK_le1 : K ≤ 1 := by omega
    have hpow_le : 2 ^ K ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hK_le1
    omega
  have hPs_eq : Ps = 2 ^ K - P := by dsimp [Ps]; omega
  have hQs_eq : Qs = 2 ^ K - Q := by dsimp [Qs]; omega
  have h2K_even : Even (2 ^ K) := by
    refine ⟨2 ^ (K - 1), ?_⟩
    have hK_eq : K = (K - 1) + 1 := by omega
    conv_lhs => rw [hK_eq, pow_succ']
    ring
  have hPs_odd : Odd Ps := by
    rw [hPs_eq]
    rcases h2K_even with ⟨t, ht⟩
    rcases hP_odd with ⟨a, ha⟩
    refine ⟨t - a - 1, ?_⟩
    omega
  have hQs_odd : Odd Qs := by
    rw [hQs_eq]
    rcases h2K_even with ⟨t, ht⟩
    rcases hQ_odd with ⟨b, hb⟩
    refine ⟨t - b - 1, ?_⟩
    omega
  have hcopP : Nat.Coprime P Ps := by
    rw [hPs_eq]
    refine (nthPrime_prime n).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have hdvd2K : P ∣ 2 ^ K := by
      have hsum : P + (2 ^ K - P) = 2 ^ K := by omega
      rw [← hsum]
      exact Nat.dvd_add dvd_rfl hdvd
    have hdvd2 : P ∣ 2 := (nthPrime_prime n).dvd_of_dvd_pow hdvd2K
    have hle2 : P ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    omega
  have hcopQ : Nat.Coprime Q Qs := by
    rw [hQs_eq]
    refine (nthPrime_prime (n + 1)).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have hdvd2K : Q ∣ 2 ^ K := by
      have hsum : Q + (2 ^ K - Q) = 2 ^ K := by omega
      rw [← hsum]
      exact Nat.dvd_add dvd_rfl hdvd
    have hdvd2 : Q ∣ 2 := (nthPrime_prime (n + 1)).dvd_of_dvd_pow hdvd2K
    have hle2 : Q ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    omega
  have h2M : 2 * M = P + Q := by omega
  have h2D : 2 * D = Q - P := by omega
  have hD_pos : 1 ≤ D := by omega
  have hM_le_2K : M ≤ 2 ^ K := by omega
  have hPs_Qs_D : (Ps - Qs) / 2 = D := by omega
  have hM_Ms : M + Ms = 2 ^ K := by dsimp [Ms]; omega
  have hMs_sub_D : Ms - D = Qs := by dsimp [Ms]; omega
  have hMs_add_D : Ms + D = Ps := by dsimp [Ms]; omega
  have hD_le_Ms : D ≤ Ms := by dsimp [Ms]; omega
  have hPsQs : Ps * Qs = Ms ^ 2 - D ^ 2 := by
    have hD2_le : D ^ 2 ≤ Ms ^ 2 := Nat.pow_le_pow_left hD_le_Ms 2
    zify [hD_le_Ms, hD2_le] at hMs_sub_D hMs_add_D ⊢
    rw [← hMs_sub_D, ← hMs_add_D]
    ring
  have hPsQs_real : (Ps : ℝ) * (Qs : ℝ) = (Ms : ℝ) ^ 2 - (D : ℝ) ^ 2 := by
    have hD2_le : D ^ 2 ≤ Ms ^ 2 := Nat.pow_le_pow_left hD_le_Ms 2
    have hcast : ((Ps * Qs : ℕ) : ℝ) = (((Ms ^ 2 - D ^ 2 : ℕ) : ℝ)) := by rw [hPsQs]
    rw [Nat.cast_mul, Nat.cast_sub hD2_le, Nat.cast_pow, Nat.cast_pow] at hcast
    exact hcast
  have h_coupled : (D : ℝ) ^ 2 = 2 * (Ms : ℝ) * hs - hs ^ 2 := by
    dsimp [hs]
    set rs := Real.sqrt ((Ps : ℝ) * (Qs : ℝ))
    have hrs_sq : rs ^ 2 = (Ms : ℝ) ^ 2 - (D : ℝ) ^ 2 := by
      dsimp [rs]
      rw [Real.sq_sqrt (by positivity), hPsQs_real]
    linear_combination hrs_sq
  have h_sag_lt : andricaSagitta n < hs := by
    have h2K_split : 2 ^ K = 2 * 2 ^ (K - 1) := by
      have hK_eq : K = (K - 1) + 1 := by omega
      conv_lhs => rw [hK_eq, pow_succ']
    have hMs_lt_M : Ms < M := by dsimp [Ms]; omega
    have hPs_lt_P : Ps < P := by omega
    have hQs_lt_Q : Qs < Q := by omega
    have hPs_pos : 1 ≤ Ps := by omega
    have hQs_pos : 1 ≤ Qs := by omega
    have hmul_lt : Ps * Qs < P * Q := by nlinarith only [hPs_lt_P, hQs_lt_Q, hPs_pos, hQs_pos]
    have hsqrt_lt : Real.sqrt ((Ps : ℝ) * (Qs : ℝ)) < Real.sqrt ((P : ℝ) * (Q : ℝ)) := by
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      exact_mod_cast hmul_lt
    have hMs_posR : (0 : ℝ) < (Ms : ℝ) := by exact_mod_cast (by omega : 0 < Ms)
    have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hden_s_pos : 0 < (Ms : ℝ) + Real.sqrt ((Ps : ℝ) * (Qs : ℝ)) := by positivity
    have hden_pos : 0 < (M : ℝ) + Real.sqrt ((P : ℝ) * (Q : ℝ)) := by positivity
    have hM_real : ((P : ℝ) + (Q : ℝ)) / 2 = (M : ℝ) := by
      have hcast : (2 : ℝ) * (M : ℝ) = (P : ℝ) + (Q : ℝ) := by exact_mod_cast h2M
      linarith
    have hPQ_real : (P : ℝ) * (Q : ℝ) = (M : ℝ) ^ 2 - (D : ℝ) ^ 2 := by
      have hD2_le : D ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega : D ≤ M) 2
      have hcast : ((P * Q : ℕ) : ℝ) = (((M ^ 2 - D ^ 2 : ℕ) : ℝ)) := by rw [hPQ]
      rw [Nat.cast_mul, Nat.cast_sub hD2_le, Nat.cast_pow, Nat.cast_pow] at hcast
      exact hcast
    have hsag_def : andricaSagitta n = (M : ℝ) - Real.sqrt ((P : ℝ) * (Q : ℝ)) := by
      unfold andricaSagitta
      dsimp [P, Q]
      rw [hM_real]
    have h_eq : andricaSagitta n = (D : ℝ) ^ 2 / ((M : ℝ) + Real.sqrt ((P : ℝ) * (Q : ℝ))) := by
      rw [hsag_def, eq_div_iff hden_pos.ne']
      calc
        ((M : ℝ) - Real.sqrt ((P : ℝ) * (Q : ℝ))) * ((M : ℝ) + Real.sqrt ((P : ℝ) * (Q : ℝ)))
            = (M : ℝ) ^ 2 - Real.sqrt ((P : ℝ) * (Q : ℝ)) ^ 2 := by ring
        _ = (M : ℝ) ^ 2 - (P : ℝ) * (Q : ℝ) := by rw [Real.sq_sqrt (by positivity)]
        _ = (D : ℝ) ^ 2 := by rw [hPQ_real]; ring
    have hs_eq : hs = (D : ℝ) ^ 2 / ((Ms : ℝ) + Real.sqrt ((Ps : ℝ) * (Qs : ℝ))) := by
      rw [eq_div_iff hden_s_pos.ne']
      dsimp [hs]
      calc
        ((Ms : ℝ) - Real.sqrt ((Ps : ℝ) * (Qs : ℝ))) * ((Ms : ℝ) + Real.sqrt ((Ps : ℝ) * (Qs : ℝ)))
            = (Ms : ℝ) ^ 2 - Real.sqrt ((Ps : ℝ) * (Qs : ℝ)) ^ 2 := by ring
        _ = (Ms : ℝ) ^ 2 - (Ps : ℝ) * (Qs : ℝ) := by rw [Real.sq_sqrt (by positivity)]
        _ = (D : ℝ) ^ 2 := by rw [hPsQs_real]; ring
    rw [h_eq, hs_eq]
    have hD2_pos : (0 : ℝ) < (D : ℝ) ^ 2 := by exact_mod_cast (pow_pos hD_pos 2)
    have hMs_lt_MR : (Ms : ℝ) < (M : ℝ) := by exact_mod_cast hMs_lt_M
    exact div_lt_div_of_pos_left hD2_pos hden_s_pos (by linarith)
  exact ⟨hPs_eq, hQs_eq, hPs_odd, hQs_odd, hcopP, hcopQ, hPs_Qs_D, hM_Ms, h_coupled, h_sag_lt⟩

/-- **T143.2 (Half-Register Binary Carry Sufficiency)**:
Whenever `2^(K - 1) < primeMidpoint n` (`1 ≤ n`) and `(primeHalfGap n)^2 ≤ 2^(K - 1)`, `AndricaAt n` holds. -/
theorem andricaAt_of_halfGap_sq_le_two_pow {n K : ℕ} (hn : 1 ≤ n)
    (hM : 2 ^ (K - 1) < primeMidpoint n) (hD : (primeHalfGap n) ^ 2 ≤ 2 ^ (K - 1)) :
    AndricaAt n :=
  (andricaAt_iff_halfGap_sq_lt_midpoint_and_totient hn).1.mpr (lt_of_le_of_lt hD hM)

/-- **T143.3 (Symmetric `2M`-Complement Midpoint & `φ(M)`-Coprime Odd Composite Pairs)**:
For `1 ≤ n` and every `1 ≤ j < primeHalfGap n` with `Odd (primeMidpoint n - j)` and
`Nat.Coprime j (primeMidpoint n)`, the symmetric pair `(M - j, M + j)` consists of pairwise coprime
odd composite integers inside `(p_n, p_{n+1})`, both coprime to `2 * M`, whose product `M^2 - j^2`
has all prime factors strictly `< p_n`. -/
theorem midpoint_reflected_coprime_odd_composite_pairs {n j : ℕ} (hn : 1 ≤ n)
    (hj1 : 1 ≤ j) (hjD : j < primeHalfGap n)
    (hodd : Odd (primeMidpoint n - j)) (hcop : Nat.Coprime j (primeMidpoint n)) :
    let M := primeMidpoint n
    let a := M - j
    let b := M + j
    nthPrime n < a ∧ a < b ∧ b < nthPrime (n + 1) ∧
      Odd a ∧ Odd b ∧ ¬ a.Prime ∧ ¬ b.Prime ∧
      Nat.Coprime a b ∧ Nat.Coprime a (2 * M) ∧ Nat.Coprime b (2 * M) ∧
      (∀ q : ℕ, q.Prime → q ∣ M ^ 2 - j ^ 2 → q < nthPrime n) := by
  intro M a b
  obtain ⟨hsub, hadd, _⟩ := midpoint_halfGap_and_equal_area_pi_annuli hn
  have hP2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hPa : nthPrime n < a := by dsimp [a, M] at *; omega
  have hab : a < b := by dsimp [a, b, M] at *; omega
  have hbQ : b < nthPrime (n + 1) := by dsimp [b, M] at *; omega
  have haQ : a < nthPrime (n + 1) := lt_trans hab hbQ
  have ha_odd : Odd a := hodd
  have hb_odd : Odd b := by
    rcases ha_odd with ⟨t, ht⟩
    refine ⟨t + j, ?_⟩
    dsimp [a, b, M] at *
    omega
  have ha_np : ¬ a.Prime := fun hp ↦
    not_le.mpr haQ ((Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp).mpr hPa)
  have hb_np : ¬ b.Prime := fun hp ↦
    not_le.mpr hbQ ((Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp).mpr (lt_trans hPa hab))
  have hcop_aM : Nat.Coprime a M := by
    refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)
    have hd1 : Nat.gcd a M ∣ a := Nat.gcd_dvd_left a M
    have hd2 : Nat.gcd a M ∣ M := Nat.gcd_dvd_right a M
    have hdj : Nat.gcd a M ∣ j := by
      have hj_eq : j = M - a := by dsimp [a, M] at *; omega
      rw [hj_eq]
      exact Nat.dvd_sub hd2 hd1
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hdj hd2
  have hcop_bM : Nat.Coprime b M := by
    refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)
    have hd1 : Nat.gcd b M ∣ b := Nat.gcd_dvd_left b M
    have hd2 : Nat.gcd b M ∣ M := Nat.gcd_dvd_right b M
    have hdj : Nat.gcd b M ∣ j := by
      have hj_eq : j = b - M := by dsimp [b, M] at *; omega
      rw [hj_eq]
      exact Nat.dvd_sub hd1 hd2
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hdj hd2
  have hcop_a2 : Nat.Coprime a 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr ha_odd.not_two_dvd_nat).symm
  have hcop_b2 : Nat.Coprime b 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hb_odd.not_two_dvd_nat).symm
  have hcop_a2M : Nat.Coprime a (2 * M) := hcop_a2.mul_right hcop_aM
  have hcop_b2M : Nat.Coprime b (2 * M) := hcop_b2.mul_right hcop_bM
  have hcop_ab : Nat.Coprime a b := by
    refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)
    have hd1 : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
    have hd2 : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    have hd2M : Nat.gcd a b ∣ 2 * M := by
      have hsum : a + b = 2 * M := by dsimp [a, b, M] at *; omega
      rw [← hsum]
      exact Nat.dvd_add hd1 hd2
    rw [← hcop_a2M.gcd_eq_one]
    exact Nat.dvd_gcd hd1 hd2M
  refine ⟨hPa, hab, hbQ, ha_odd, hb_odd, ha_np, hb_np, hcop_ab, hcop_a2M, hcop_b2M, ?_⟩
  -- Bertrand bound Q < 2 * P implies every composite x in (P, Q) has prime factors < P
  obtain ⟨p', hp', hlt_p', hle_2P⟩ := Nat.exists_prime_lt_and_le_two_mul (nthPrime n) (by omega)
  have hnot_2P : ¬ Nat.Prime (2 * nthPrime n) := Nat.not_prime_mul (by decide) (by omega)
  have hp'_lt : p' < 2 * nthPrime n := lt_of_le_of_ne hle_2P (fun heq ↦ hnot_2P (heq ▸ hp'))
  have hQ_le_p' : nthPrime (n + 1) ≤ p' :=
    (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp').mpr hlt_p'
  have hQ_lt_2P : nthPrime (n + 1) < 2 * nthPrime n := lt_of_le_of_lt hQ_le_p' hp'_lt
  have hprod_eq : M ^ 2 - j ^ 2 = a * b := by
    have hjM : j ≤ M := by dsimp [M] at *; omega
    have hj2M2 : j ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hjM 2
    dsimp [a, b]
    zify [hjM, hj2M2]
    ring
  intro q hq hdvd
  rw [hprod_eq] at hdvd
  have hcomp_bound : ∀ x : ℕ, 0 < x → x < 2 * nthPrime n → ¬ x.Prime → q ∣ x → q < nthPrime n := by
    intro x hx_pos hx_lt hx_np ⟨k, hk⟩
    have hk0 : k ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hk; omega
    have hk1 : k ≠ 1 := fun h1 ↦ hx_np (by rw [hk, h1, mul_one]; exact hq)
    have hk2 : 2 ≤ k := by omega
    have h2q : 2 * q ≤ q * k := by
      calc
        2 * q = q * 2 := mul_comm 2 q
        _ ≤ q * k := Nat.mul_le_mul_left q hk2
    omega
  rcases hq.dvd_mul.mp hdvd with hqa | hqb
  · exact hcomp_bound a (by omega) (by omega) ha_np hqa
  · exact hcomp_bound b (by omega) (by omega) hb_np hqb

end Andrica
