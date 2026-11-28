import Andrica.TwosComplementGhostCarryAndMidpointTotient

/-!
# Task `T169` — `2M`-Complement Midpoint Rough Prime Uniqueness (`q ≥ 2D - 1`) & All-`j` Bertrand Smoothness

Isolated Neon proof task (`Andrica/Tasks/T169_MidpointReflectedRoughCoprimeUniqueness.lean`).
Read `Andrica/TwosComplementGhostCarryAndMidpointTotient.lean` (`T143.3`: `midpoint_reflected_coprime_odd_composite_pairs`,
especially lines `202–285` for the Bertrand `nthPrime (n + 1) < 2 * nthPrime n` argument) and
`Andrica/MidpointSagittaGateway.lean` (`midpoint_halfGap_and_equal_area_pi_annuli`) first!

Gate-0 verified across **`1,548` prime gaps (`44,760` prime-factor incidences) and `16,458` all-parity midpoint pairs `< 10^7`**
(`0` violations) in `research/scratch/wave36_coupled_midpoint_and_kummer_endgame.py` and `research/scratch/wave36_gate0_t167_t170.py`:
1. `dvd_sub_sq_of_dvd_midpoint_pair_prod`:
   For all `j₁ ≤ j₂ ≤ M`, `(M ^ 2 - j₁ ^ 2) - (M ^ 2 - j₂ ^ 2) = j₂ ^ 2 - j₁ ^ 2 = (j₂ - j₁) * (j₂ + j₁)`, so
   `Nat.gcd (M ^ 2 - j₁ ^ 2) (M ^ 2 - j₂ ^ 2) ∣ (j₂ - j₁) * (j₂ + j₁)`.
2. `prime_dvd_midpoint_pair_prod_unique_of_ge`:
   For `1 ≤ n`, every prime `q ≥ 2 * primeHalfGap n - 1` divides `primeMidpoint n ^ 2 - j ^ 2` for **at most one**
   `j ∈ Finset.Ico 1 (primeHalfGap n)` (**no** parity or coprimality assumption on `j` needed!):
   if `j₁ < j₂ < D`, then `q ∣ (j₂ - j₁) * (j₂ + j₁)` by `T169.1`, where `0 < j₂ - j₁ < D ≤ 2 * D - 1 ≤ q` and
   `0 < j₂ + j₁ ≤ 2 * D - 3 < q`, contradicting `q.Prime.dvd_mul` + `Nat.le_of_dvd`!
3. `prime_lt_nthPrime_of_dvd_midpoint_pair_prod`:
   Upgrades `T143.3`'s prime-factor bound by dropping both `Odd (M - j)` and `Nat.Coprime j M`: for `1 ≤ n` and **every**
   `j ∈ Finset.Ico 1 (primeHalfGap n)`, every prime `q ∣ primeMidpoint n ^ 2 - j ^ 2` satisfies `q < nthPrime n`!
   *Proof*: `M ^ 2 - j ^ 2 = (M - j) * (M + j)` (`zify` / `omega` using `j < D ≤ M`). Both `a := M - j` and `b := M + j`
   lie strictly inside `(nthPrime n, nthPrime (n + 1))`, so neither is prime; hence if `q ∣ a` (resp. `q ∣ b`), the cofactor
   `a / q` (resp. `b / q`) is `≥ 2`, giving `2 * q ≤ b < nthPrime (n + 1) < 2 * nthPrime n` (`via Nat.exists_prime_lt_and_le_two_mul`,
   exactly as in `TwosComplementGhostCarryAndMidpointTotient.lean` lines `257–284`), so `q < nthPrime n`!
4. `card_rough_midpoint_wings_le_primes_Ico`:
   Applies `Classical.choose` + `Finset.card_le_card_of_injOn` using `T169.2` and `T169.3` to inject any `(2 * D - 1)`-rough
   subset `S ⊆ Finset.Ico 1 (primeHalfGap n)` into `(Finset.Ico (2 * primeHalfGap n - 1) (nthPrime n)).filter Nat.Prime`.

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T169.1 (Exact Midpoint-Pair GCD Elimination Identity)**:
For `j₁ ≤ j₂ ≤ M`, `gcd(M^2 - j₁^2, M^2 - j₂^2) ∣ (j₂ - j₁) * (j₂ + j₁)`. -/
theorem dvd_sub_sq_of_dvd_midpoint_pair_prod {M j₁ j₂ : ℕ}
    (hj₁₂ : j₁ ≤ j₂) (hj₂M : j₂ ≤ M) :
    Nat.gcd (M ^ 2 - j₁ ^ 2) (M ^ 2 - j₂ ^ 2) ∣ (j₂ - j₁) * (j₂ + j₁) := by
  have hj₁₂_sq : j₁ ^ 2 ≤ j₂ ^ 2 := Nat.pow_le_pow_left hj₁₂ 2
  have hj₂M_sq : j₂ ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hj₂M 2
  have hj₁M_sq : j₁ ^ 2 ≤ M ^ 2 := le_trans hj₁₂_sq hj₂M_sq
  have hsub_le : M ^ 2 - j₂ ^ 2 ≤ M ^ 2 - j₁ ^ 2 := Nat.sub_le_sub_left hj₁₂_sq (M ^ 2)
  have h_eq : (M ^ 2 - j₁ ^ 2) - (M ^ 2 - j₂ ^ 2) = (j₂ - j₁) * (j₂ + j₁) := by
    zify [hj₁₂, hj₁M_sq, hj₂M_sq, hsub_le]
    ring
  rw [← h_eq]
  exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

/-- **T169.2 (Universal `(2D - 1)`-Rough Prime Uniqueness Across Midpoint Wings)**:
For `1 ≤ n` and every prime `q ≥ 2 * primeHalfGap n - 1`, at most one `j ∈ [1, D)` satisfies `q ∣ M^2 - j^2`. -/
theorem prime_dvd_midpoint_pair_prod_unique_of_ge {n q j₁ j₂ : ℕ}
    (hn : 1 ≤ n) (hq : q.Prime) (hq_ge : 2 * primeHalfGap n - 1 ≤ q)
    (hj₁ : j₁ ∈ Finset.Ico 1 (primeHalfGap n))
    (hj₂ : j₂ ∈ Finset.Ico 1 (primeHalfGap n))
    (hd₁ : q ∣ primeMidpoint n ^ 2 - j₁ ^ 2)
    (hd₂ : q ∣ primeMidpoint n ^ 2 - j₂ ^ 2) :
    j₁ = j₂ := by
  by_contra hne
  obtain ⟨hsub, _, _⟩ := midpoint_halfGap_and_equal_area_pi_annuli hn
  have hP2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have aux : ∀ {a b : ℕ}, a ∈ Finset.Ico 1 (primeHalfGap n) →
      b ∈ Finset.Ico 1 (primeHalfGap n) → a < b →
      q ∣ primeMidpoint n ^ 2 - a ^ 2 → q ∣ primeMidpoint n ^ 2 - b ^ 2 → False := by
    intro a b ha hb hab hda hdb
    rw [Finset.mem_Ico] at ha hb
    have hbM : b ≤ primeMidpoint n := by omega
    have hgcd : q ∣ (b - a) * (b + a) :=
      dvd_trans (Nat.dvd_gcd hda hdb) (dvd_sub_sq_of_dvd_midpoint_pair_prod (le_of_lt hab) hbM)
    rcases hq.dvd_mul.mp hgcd with hq_sub | hq_add
    · have hle : q ≤ b - a := Nat.le_of_dvd (by omega) hq_sub
      omega
    · have hle : q ≤ b + a := Nat.le_of_dvd (by omega) hq_add
      omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux hj₁ hj₂ h hd₁ hd₂
  · exact aux hj₂ hj₁ h hd₂ hd₁

/-- **T169.3 (All-`j` Bertrand Smoothness `< nthPrime n` Across Every Midpoint Wing Pair)**:
Drops parity and coprimality from `T143.3`: for `1 ≤ n` and every `1 ≤ j < primeHalfGap n`, every prime factor of
`primeMidpoint n ^ 2 - j ^ 2` is strictly `< nthPrime n`. -/
theorem prime_lt_nthPrime_of_dvd_midpoint_pair_prod {n j q : ℕ}
    (hn : 1 ≤ n) (hj : j ∈ Finset.Ico 1 (primeHalfGap n))
    (hq : q.Prime) (hdvd : q ∣ primeMidpoint n ^ 2 - j ^ 2) :
    q < nthPrime n := by
  obtain ⟨hsub, hadd, _⟩ := midpoint_halfGap_and_equal_area_pi_annuli hn
  have hP2 : 2 ≤ nthPrime n := two_le_nthPrime n
  rw [Finset.mem_Ico] at hj
  set M := primeMidpoint n
  set a := M - j
  set b := M + j
  have hPa : nthPrime n < a := by dsimp [a, M] at *; omega
  have hab : a < b := by dsimp [a, b, M] at *; omega
  have hbQ : b < nthPrime (n + 1) := by dsimp [b, M] at *; omega
  have haQ : a < nthPrime (n + 1) := lt_trans hab hbQ
  have ha_np : ¬ a.Prime := fun hp ↦
    not_le.mpr haQ ((Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp).mpr hPa)
  have hb_np : ¬ b.Prime := fun hp ↦
    not_le.mpr hbQ ((Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp).mpr (lt_trans hPa hab))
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

/-- **T169.4 (`(2D - 1)`-Rough Midpoint-Wing Injection Into Primes in `[2D - 1, p_n)`)**:
Every subset `S ⊆ [1, D)` whose midpoint pair products `M^2 - j^2` admit a prime factor `q ≥ 2D - 1` satisfies
`S.card ≤ #{q ∈ [2D - 1, p_n) : q.Prime}`. -/
theorem card_rough_midpoint_wings_le_primes_Ico {n : ℕ} (S : Finset ℕ)
    (hn : 1 ≤ n) (hS : S ⊆ Finset.Ico 1 (primeHalfGap n))
    (hrough : ∀ j ∈ S, ∃ q : ℕ, q.Prime ∧ 2 * primeHalfGap n - 1 ≤ q ∧
      q ∣ primeMidpoint n ^ 2 - j ^ 2) :
    S.card ≤ ((Finset.Ico (2 * primeHalfGap n - 1) (nthPrime n)).filter Nat.Prime).card := by
  let f : ℕ → ℕ := fun j ↦ if hj : j ∈ S then Classical.choose (hrough j hj) else 0
  have hf_spec : ∀ j (hj : j ∈ S), (f j).Prime ∧ 2 * primeHalfGap n - 1 ≤ f j ∧
      f j ∣ primeMidpoint n ^ 2 - j ^ 2 := by
    intro j hj
    dsimp [f]
    split_ifs
    exact Classical.choose_spec (hrough j hj)
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro j hj
    obtain ⟨hq, hq_ge, hdvd⟩ := hf_spec j hj
    have hq_lt : f j < nthPrime n :=
      prime_lt_nthPrime_of_dvd_midpoint_pair_prod hn (hS hj) hq hdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq_ge, hq_lt⟩, hq⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    obtain ⟨hq₁, hq_ge₁, hdvd₁⟩ := hf_spec j₁ hj₁
    obtain ⟨_, _, hdvd₂⟩ := hf_spec j₂ hj₂
    rw [← heq] at hdvd₂
    exact prime_dvd_midpoint_pair_prod_unique_of_ge hn hq₁ hq_ge₁
      (hS hj₁) (hS hj₂) hdvd₁ hdvd₂

end Andrica
