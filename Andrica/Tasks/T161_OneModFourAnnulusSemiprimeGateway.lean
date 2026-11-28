import Andrica.CubeRootRoughDivisorAnnihilation

/-!
# Task `T161` — `1 (mod 4)` Primitive `π`-Annulus Semiprime Dichotomy & `7.96 : 1` Endgame Gateway `3Y`

Formalizes Direction 1's norm-deduplicated primitive `π`-annulus sieve reduction:
1. `mod_four_eq_one_of_mul_mod_four_eq_one`:
   Automatic mod-`4` propagation `(q₁ * q₂) % 4 = 1 ∧ q₁ % 4 = 1 → q₂ % 4 = 1` (sieving `q₁ % 4 = 3`
   below `⌊√U_n⌋` on `m % 4 = 1` automatically forces the cofactor `q₂ > ⌊√U_n⌋` to satisfy `q₂ % 4 = 1`!).
2. `one_mod_four_cube_rough_prime_or_semiprime`:
   Every `m ∈ counterexampleInterval n \ {(s + 1)^2}` with `m % 4 = 1`, `3 ≤ d`, `U_n < d^3`,
   `d ≤ m.minFac`, and no `3 (mod 4)` prime divisor in `[d, ⌊√U_n⌋]` is **either** a `1 (mod 4)` prime
   or a `(1, 1 mod 4)` balanced semiprime `q₁ * q₂` (`q₁ < q₂`, reducing balanced semiprimes by `4×`
   while retaining `50%` of primes: asymptotic dominance `0.5000 : 0.06283 = 7.96 : 1`!).
3. `andricaAt_of_one_mod_four_sifted_card_gt_semiprimes`:
   **Endgame Gateway `3Y`**: Strict inequality between `(1, 1 mod 4)` balanced semiprimes and the
   `1 (mod 4)` sifted interval cardinality unconditionally forces `AndricaAt n`.
-/

namespace Andrica

/-- **T161.1 (Automatic Mod-`4` Cofactor Propagation)**:
If `(q₁ * q₂) % 4 = 1` and `q₁ % 4 = 1`, then `q₂ % 4 = 1`. -/
theorem mod_four_eq_one_of_mul_mod_four_eq_one {q₁ q₂ : ℕ}
    (hmul : (q₁ * q₂) % 4 = 1) (hq₁ : q₁ % 4 = 1) :
    q₂ % 4 = 1 := by
  have hmod : (q₁ * q₂) % 4 = ((q₁ % 4) * (q₂ % 4)) % 4 := Nat.mul_mod q₁ q₂ 4
  rw [hq₁, one_mul, Nat.mod_mod] at hmod
  omega

/-- **T161.2 (`1 (mod 4)` Primitive `π`-Annulus Prime-or-`(1,1)`-Semiprime Dichotomy)**:
Above cube-root roughness (`3 ≤ d`, `U_n < d^3`), every non-square `m ∈ counterexampleInterval n`
with `m % 4 = 1`, `d ≤ m.minFac`, and no `3 (mod 4)` prime divisor `≤ ⌊√U_n⌋` is either prime or a
distinct-prime product `q₁ * q₂` with **both** `q₁ % 4 = 1` and `q₂ % 4 = 1`. -/
theorem one_mod_four_cube_rough_prime_or_semiprime {n m d : ℕ}
    (hm : m ∈ counterexampleInterval n) (hm4 : m % 4 = 1)
    (hd3 : 3 ≤ d) (hcube : counterexampleUpper n < d ^ 3)
    (hrough : d ≤ m.minFac) (hnsq : m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2)
    (hno3 : ∀ q ∈ Finset.Icc d (Nat.sqrt (counterexampleUpper n)),
      q.Prime → q % 4 = 3 → ¬(q ∣ m)) :
    m.Prime ∨
      ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ d ≤ q₁ ∧ q₁ < q₂ ∧
        q₁ ≤ Nat.sqrt (counterexampleUpper n) ∧ q₁ % 4 = 1 ∧ q₂ % 4 = 1 ∧ q₁ * q₂ = m := by
  by_cases hmP : m.Prime
  · exact Or.inl hmP
  · right
    have hlen : m.primeFactorsList.length ≤ 2 :=
      primeFactorsList_length_le_two_of_cube_gt hm hcube hrough
    have hmI := Finset.mem_Ioc.mp hm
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
      exact False.elim (hmP (hprod ▸ hqP))
    | [a, b] =>
      have ha_mem : a ∈ m.primeFactorsList := by simp [hL]
      have hb_mem : b ∈ m.primeFactorsList := by simp [hL]
      have haP : a.Prime := Nat.prime_of_mem_primeFactorsList ha_mem
      have hbP : b.Prime := Nat.prime_of_mem_primeFactorsList hb_mem
      have hab_eq : a * b = m := by
        rw [hL] at hprod
        simpa using hprod
      have ha_ge : d ≤ a :=
        le_trans hrough (Nat.minFac_le_of_dvd haP.two_le (hab_eq ▸ dvd_mul_right a b))
      have hb_ge : d ≤ b :=
        le_trans hrough (Nat.minFac_le_of_dvd hbP.two_le (hab_eq ▸ dvd_mul_left b a))
      have hab_ne : a ≠ b := by
        intro heq
        apply hnsq
        refine (sqrt_succ_sq_mem_and_unique_sq n).2 m hm ?_
        exact ⟨b, by rw [← hab_eq, heq]⟩
      have h_order :
          ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ d ≤ q₁ ∧ q₁ < q₂ ∧ q₁ * q₂ = m := by
        rcases lt_or_gt_of_ne hab_ne with hlt | hgt
        · exact ⟨a, b, haP, hbP, ha_ge, hlt, hab_eq⟩
        · exact ⟨b, a, hbP, haP, hb_ge, hgt, by rw [mul_comm, hab_eq]⟩
      rcases h_order with ⟨q₁, q₂, hq₁P, hq₂P, hq₁_ge, hlt, hmul⟩
      have hq₁_sq : q₁ ^ 2 ≤ counterexampleUpper n := by
        have h1 : q₁ * q₁ ≤ q₁ * q₂ := Nat.mul_le_mul_left q₁ hlt.le
        rw [sq]
        exact le_trans h1 (hmul.symm ▸ hmI.2)
      have hq₁_le_sqrt : q₁ ≤ Nat.sqrt (counterexampleUpper n) := Nat.le_sqrt'.mpr hq₁_sq
      have hq₁_mem : q₁ ∈ Finset.Icc d (Nat.sqrt (counterexampleUpper n)) :=
        Finset.mem_Icc.mpr ⟨hq₁_ge, hq₁_le_sqrt⟩
      have hq₁_odd : q₁ % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one q₁ with h0 | h1
        · have hdvd2 : 2 ∣ q₁ := Nat.dvd_of_mod_eq_zero h0
          have heq2 : 2 = q₁ := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq₁P).mp hdvd2
          omega
        · exact h1
      have hq₁_mod4 : q₁ % 4 = 1 := by
        have h13 : q₁ % 4 = 1 ∨ q₁ % 4 = 3 := by omega
        rcases h13 with h1 | h3
        · exact h1
        · exact False.elim (hno3 q₁ hq₁_mem hq₁P h3 ⟨q₂, hmul.symm⟩)
      have hq₂_mod4 : q₂ % 4 = 1 :=
        mod_four_eq_one_of_mul_mod_four_eq_one (hmul.symm ▸ hm4) hq₁_mod4
      exact ⟨q₁, q₂, hq₁P, hq₂P, hq₁_ge, hlt, hq₁_le_sqrt, hq₁_mod4, hq₂_mod4, hmul⟩
    | _ :: _ :: _ :: _ =>
      simp [hL] at hlen

/-- **T161.3 (Endgame Gateway `3Y` — `1 (mod 4)` Primitive `π`-Annulus Semiprime Dominance Gateway)**:
Whenever `3 ≤ d` and `counterexampleUpper n < d ^ 3`, if the sifted `1 (mod 4)` candidate set has
strictly larger cardinality than the `(1, 1 mod 4)` balanced-semiprime pairs `(q₁, q₂)`, then
`AndricaAt n` holds unconditionally. -/
theorem andricaAt_of_one_mod_four_sifted_card_gt_semiprimes {n d : ℕ}
    (hd3 : 3 ≤ d) (hcube : counterexampleUpper n < d ^ 3)
    (hgt :
      ((((Finset.Icc d (Nat.sqrt (counterexampleUpper n))).filter
          (fun q₁ ↦ q₁.Prime ∧ q₁ % 4 = 1)).sigma
        (fun q₁ ↦ (Finset.Ioc (max q₁ (nthPrime n / q₁)) (counterexampleUpper n / q₁)).filter
          (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1))).card) <
      ((counterexampleInterval n).filter (fun m ↦
        m % 4 = 1 ∧ d ≤ m.minFac ∧ m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2 ∧
          ∀ q ∈ Finset.Icc d (Nat.sqrt (counterexampleUpper n)),
            q.Prime → q % 4 = 3 → ¬(q ∣ m))).card) :
    AndricaAt n := by
  by_contra hnot
  set S := (counterexampleInterval n).filter (fun m ↦
    m % 4 = 1 ∧ d ≤ m.minFac ∧ m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2 ∧
      ∀ q ∈ Finset.Icc d (Nat.sqrt (counterexampleUpper n)),
        q.Prime → q % 4 = 3 → ¬(q ∣ m))
  set Ppairs :=
    (((Finset.Icc d (Nat.sqrt (counterexampleUpper n))).filter
        (fun q₁ ↦ q₁.Prime ∧ q₁ % 4 = 1)).sigma
      (fun q₁ ↦ (Finset.Ioc (max q₁ (nthPrime n / q₁)) (counterexampleUpper n / q₁)).filter
        (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1)))
  let f : ℕ → Σ _ : ℕ, ℕ := fun m ↦ ⟨m.minFac, m / m.minFac⟩
  have hmaps : ∀ m ∈ S, f m ∈ Ppairs := by
    intro m hmS
    rcases Finset.mem_filter.mp hmS with ⟨hmI, hm4, hrough, hnsq, hno3⟩
    have hm_np : ¬ m.Prime := not_prime_of_mem_counterexampleInterval hnot hmI
    rcases one_mod_four_cube_rough_prime_or_semiprime hmI hm4 hd3 hcube hrough hnsq hno3 with
      hmP | ⟨q₁, q₂, hq₁P, hq₂P, hq₁_ge, hlt, hq₁_sqrt, hq₁4, hq₂4, hmul⟩
    · exact False.elim (hm_np hmP)
    · have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
      have hmI_bounds := Finset.mem_Ioc.mp hmI
      have hm_ne1 : m ≠ 1 := by omega
      have hmf_prime : m.minFac.Prime := Nat.minFac_prime hm_ne1
      have hmf_le_q₁ : m.minFac ≤ q₁ :=
        Nat.minFac_le_of_dvd hq₁P.two_le ⟨q₂, hmul.symm⟩
      have hmf_dvd_mul : m.minFac ∣ q₁ * q₂ := hmul ▸ Nat.minFac_dvd m
      have hmf_eq_q₁ : m.minFac = q₁ := by
        rcases hmf_prime.dvd_mul.mp hmf_dvd_mul with hd1 | hd2
        · exact (Nat.prime_dvd_prime_iff_eq hmf_prime hq₁P).mp hd1
        · have heq2 := (Nat.prime_dvd_prime_iff_eq hmf_prime hq₂P).mp hd2
          omega
      have hdiv_eq_q₂ : m / m.minFac = q₂ := by
        rw [hmf_eq_q₁, ← hmul, Nat.mul_div_right q₂ hq₁P.pos]
      have hq₁_pos : 0 < q₁ := hq₁P.pos
      have hp_div_lt : nthPrime n / q₁ < q₂ := by
        refine (Nat.div_lt_iff_lt_mul hq₁_pos).mpr ?_
        rw [mul_comm, hmul]
        exact hmI_bounds.1
      have hq₂_le_div : q₂ ≤ counterexampleUpper n / q₁ := by
        refine (Nat.le_div_iff_mul_le hq₁_pos).mpr ?_
        rw [mul_comm, hmul]
        exact hmI_bounds.2
      dsimp [f, Ppairs]
      rw [hdiv_eq_q₂, hmf_eq_q₁, Finset.mem_sigma]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq₁_ge, hq₁_sqrt⟩, hq₁P, hq₁4⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨max_lt hlt hp_div_lt, hq₂_le_div⟩, hq₂P, hq₂4⟩
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hf1 : (f m₁).1 = (f m₂).1 := congrArg (fun x : Σ _ : ℕ, ℕ ↦ x.1) heq
    have hf2 : (f m₁).2 = (f m₂).2 := congrArg (fun x : Σ _ : ℕ, ℕ ↦ x.2) heq
    dsimp [f] at hf1 hf2
    have hprod1 : m₁.minFac * (m₁ / m₁.minFac) = m₁ := Nat.mul_div_cancel' (Nat.minFac_dvd m₁)
    have hprod2 : m₂.minFac * (m₂ / m₂.minFac) = m₂ := Nat.mul_div_cancel' (Nat.minFac_dvd m₂)
    rw [← hprod1, ← hprod2, hf2, hf1]
  have hcard_le : S.card ≤ Ppairs.card := Finset.card_le_card_of_injOn f hmaps hinj
  omega

end Andrica
