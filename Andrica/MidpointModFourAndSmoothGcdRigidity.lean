import Andrica.MidpointReflectedRoughCoprimeUniqueness
import Andrica.JacobiDivisorAnnihilatorAndBuchstabGateway

/-!
# Universal `m ≡ 3 (mod 4)` Jacobi Vanishing, Even-Midpoint `2M`-Complement Annihilation & `(2D - 3)`-Smooth GCD Rigidity (`T174`)

Proves four unconditional structural theorems connecting Jacobi's two-square divisor sum `J(m)` (`jacobiTwoSqDivSum`)
with `2M`-complement midpoint pairs `(M - j, M + j)` and pairwise GCD smoothness across `M^2 - j^2`:
1. `jacobiTwoSqDivSum_eq_zero_of_mod_four_eq_three` (`T174.1`):
   For **every** natural number `m : ℕ` (`squarefree or non-squarefree`), `m % 4 = 3 → jacobiTwoSqDivSum m = 0`
   via the divisor-complement involution `d ↦ m / d`.
2. `jacobiTwoSqDivSum_midpoint_pair_eq_zero_of_even_midpoint` (`T174.2`):
   Whenever `1 ≤ n`, `Even (primeMidpoint n)`, and `j ∈ [1, D)` with `Odd (primeMidpoint n - j)`,
   one of `M - j` or `M + j` is `≡ 3 (mod 4)`, forcing `J(M - j) * J(M + j) = 0` and
   `Nat.Coprime j M → J(M^2 - j^2) = 0`.
3. `prime_le_two_mul_halfGap_sub_three_of_dvd_gcd_midpoint_pair` (`T174.3`):
   Sharpens `T169.2`: for `1 ≤ n` and `1 ≤ j₁ < j₂ < primeHalfGap n`, every prime factor of
   `gcd(M^2 - j₁^2, M^2 - j₂^2)` is `≤ 2 * primeHalfGap n - 3`.
4. `pairwise_coprime_rough_divisors_of_midpoint_wings` (`T174.4`):
   Every family `r : ℕ → ℕ` of `(2D - 2)`-rough divisors `r j ∣ M^2 - j^2` across `j ∈ [1, D)` is
   pairwise coprime and lifts individual divisibility `r j ∣ L` to `(∏ j ∈ [1, D), r j) ∣ L`.
-/

namespace Andrica

/-- **T174.1 (Universal `m ≡ 3 (mod 4)` Jacobi Divisor-Sum Vanishing)**:
For every `m : ℕ` (`squarefree or non-squarefree`), `m % 4 = 3 → jacobiTwoSqDivSum m = 0`. -/
theorem jacobiTwoSqDivSum_eq_zero_of_mod_four_eq_three {m : ℕ} (hm : m % 4 = 3) :
    jacobiTwoSqDivSum m = 0 := by
  have hm0 : m ≠ 0 := by omega
  have hm_chi : chiFourReal m = -1 := by
    unfold chiFourReal
    have hm2 : m % 2 ≠ 0 := by omega
    simp [hm2, hm]
  have hvals : ∀ k : ℕ, chiFourReal k = 0 ∨ chiFourReal k = 1 ∨ chiFourReal k = -1 := by
    intro k
    unfold chiFourReal
    split_ifs <;> simp
  have hneg : jacobiTwoSqDivSum m = -jacobiTwoSqDivSum m := by
    unfold jacobiTwoSqDivSum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun d ↦ m / d) (fun d ↦ m / d) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, hm0⟩
    · intro d hd
      have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, hm0⟩
    · intro d hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm0
    · intro d hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm0
    · intro d hd
      have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hmul : chiFourReal d * chiFourReal (m / d) = -1 := by
        rw [← chiFourReal_mul_and_period_four_sum.1 d (m / d), Nat.mul_div_cancel' hd_dvd, hm_chi]
      rcases hvals d with h1 | h1 | h1 <;> rcases hvals (m / d) with h2 | h2 | h2
      · rw [h1, h2] at hmul; norm_num at hmul
      · rw [h1, h2] at hmul; norm_num at hmul
      · rw [h1, h2] at hmul; norm_num at hmul
      · rw [h1, h2] at hmul; norm_num at hmul
      · rw [h1, h2] at hmul; norm_num at hmul
      · rw [h1, h2]; norm_num
      · rw [h1, h2] at hmul; norm_num at hmul
      · rw [h1, h2]
      · rw [h1, h2] at hmul; norm_num at hmul
  linarith

/-- **T174.2 (Even-Midpoint `2M`-Complement Jacobi Annihilation)**:
Whenever `1 ≤ n`, `Even (primeMidpoint n)`, and `j ∈ [1, D)` with `Odd (M - j)`, one of `M ± j` is `≡ 3 (mod 4)`,
so `J(M - j) * J(M + j) = 0`, and `Coprime j M → J(M^2 - j^2) = 0`. -/
theorem jacobiTwoSqDivSum_midpoint_pair_eq_zero_of_even_midpoint {n j : ℕ}
    (hn : 1 ≤ n) (heven : Even (primeMidpoint n))
    (hj : j ∈ Finset.Ico 1 (primeHalfGap n))
    (hodd : Odd (primeMidpoint n - j)) :
    jacobiTwoSqDivSum (primeMidpoint n - j) * jacobiTwoSqDivSum (primeMidpoint n + j) = 0 ∧
      (Nat.Coprime j (primeMidpoint n) →
        jacobiTwoSqDivSum (primeMidpoint n ^ 2 - j ^ 2) = 0) := by
  obtain ⟨hsub, _, _⟩ := midpoint_halfGap_and_equal_area_pi_annuli hn
  have hP2 : 2 ≤ nthPrime n := two_le_nthPrime n
  rw [Finset.mem_Ico] at hj
  have hjM : j ≤ primeMidpoint n := by omega
  have hmod3 : (primeMidpoint n - j) % 4 = 3 ∨ (primeMidpoint n + j) % 4 = 3 := by
    rcases heven with ⟨k, hk⟩
    rcases hodd with ⟨r, hr⟩
    omega
  have hprod0 :
      jacobiTwoSqDivSum (primeMidpoint n - j) * jacobiTwoSqDivSum (primeMidpoint n + j) = 0 := by
    rcases hmod3 with h3 | h3
    · rw [jacobiTwoSqDivSum_eq_zero_of_mod_four_eq_three h3, zero_mul]
    · rw [jacobiTwoSqDivSum_eq_zero_of_mod_four_eq_three h3, mul_zero]
  refine ⟨hprod0, ?_⟩
  intro hcop
  obtain ⟨_, _, _, _, _, _, _, hcop_ab, _, _, _⟩ :=
    midpoint_reflected_coprime_odd_composite_pairs hn hj.1 hj.2 hodd hcop
  have hsq : primeMidpoint n ^ 2 - j ^ 2 = (primeMidpoint n - j) * (primeMidpoint n + j) := by
    have hjM2 : j ^ 2 ≤ primeMidpoint n ^ 2 := Nat.pow_le_pow_left hjM 2
    zify [hjM, hjM2]
    ring
  rw [hsq, jacobiTwoSqDivSum_mul_two_and_prime_eval.1 _ _ hcop_ab, hprod0]

/-- **T174.3 (Sharp `(2D - 3)`-Smoothness of Pairwise Midpoint-Product GCDs)**:
For `1 ≤ n` and `1 ≤ j₁ < j₂ < primeHalfGap n`, every prime factor of `gcd(M^2 - j₁^2, M^2 - j₂^2)` is `≤ 2D - 3`. -/
theorem prime_le_two_mul_halfGap_sub_three_of_dvd_gcd_midpoint_pair {n j₁ j₂ q : ℕ}
    (hn : 1 ≤ n) (hj₁ : 1 ≤ j₁) (h₁₂ : j₁ < j₂) (hj₂ : j₂ < primeHalfGap n)
    (hq : q.Prime)
    (hdvd : q ∣ Nat.gcd (primeMidpoint n ^ 2 - j₁ ^ 2) (primeMidpoint n ^ 2 - j₂^2)) :
    q ≤ 2 * primeHalfGap n - 3 := by
  obtain ⟨hsub, _, _⟩ := midpoint_halfGap_and_equal_area_pi_annuli hn
  have hP2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hj₂M : j₂ ≤ primeMidpoint n := by omega
  have hgcd : q ∣ (j₂ - j₁) * (j₂ + j₁) :=
    dvd_trans hdvd (dvd_sub_sq_of_dvd_midpoint_pair_prod h₁₂.le hj₂M)
  rcases hq.dvd_mul.mp hgcd with hq_sub | hq_add
  · have hle : q ≤ j₂ - j₁ := Nat.le_of_dvd (by omega) hq_sub
    omega
  · have hle : q ≤ j₂ + j₁ := Nat.le_of_dvd (by omega) hq_add
    omega

/-- **T174.4 (Pairwise Coprimality & Product Divisibility of `(2D - 2)`-Rough Midpoint Wing Divisors)**:
Every family `r : ℕ → ℕ` of `(2D - 2)`-rough divisors `r j ∣ M^2 - j^2` on `j ∈ [1, D)` is pairwise coprime,
so common divisibility `∀ j ∈ [1, D), r j ∣ L` lifts to `(∏ j ∈ [1, D), r j) ∣ L`. -/
theorem pairwise_coprime_rough_divisors_of_midpoint_wings {n : ℕ} (hn : 1 ≤ n)
    (r : ℕ → ℕ)
    (hr_dvd : ∀ j ∈ Finset.Ico 1 (primeHalfGap n), r j ∣ primeMidpoint n ^ 2 - j ^ 2)
    (hr_rough : ∀ j ∈ Finset.Ico 1 (primeHalfGap n), ∀ q : ℕ, q.Prime → q ∣ r j →
      2 * primeHalfGap n - 2 ≤ q) :
    Set.Pairwise (↑(Finset.Ico 1 (primeHalfGap n)) : Set ℕ)
      (fun j₁ j₂ ↦ Nat.Coprime (r j₁) (r j₂)) ∧
    (∀ {L : ℕ}, (∀ j ∈ Finset.Ico 1 (primeHalfGap n), r j ∣ L) →
      (∏ j ∈ Finset.Ico 1 (primeHalfGap n), r j) ∣ L) := by
  have hpair :
      Set.Pairwise (↑(Finset.Ico 1 (primeHalfGap n)) : Set ℕ)
        (fun j₁ j₂ ↦ Nat.Coprime (r j₁) (r j₂)) := by
    have aux : ∀ {a b : ℕ}, a ∈ Finset.Ico 1 (primeHalfGap n) →
        b ∈ Finset.Ico 1 (primeHalfGap n) → a < b → Nat.Coprime (r a) (r b) := by
      intro a b ha hb hab
      by_contra hnc
      set g := Nat.gcd (r a) (r b)
      have hg1 : g ≠ 1 := fun h1 ↦ hnc (Nat.coprime_iff_gcd_eq_one.mpr h1)
      set q := g.minFac
      have hq : q.Prime := Nat.minFac_prime hg1
      have hqg : q ∣ g := Nat.minFac_dvd g
      have hqa : q ∣ r a := dvd_trans hqg (Nat.gcd_dvd_left _ _)
      have hqb : q ∣ r b := dvd_trans hqg (Nat.gcd_dvd_right _ _)
      have hq_ge : 2 * primeHalfGap n - 2 ≤ q := hr_rough a ha q hq hqa
      have hq_gcd : q ∣ Nat.gcd (primeMidpoint n ^ 2 - a ^ 2) (primeMidpoint n ^ 2 - b ^ 2) :=
        Nat.dvd_gcd (dvd_trans hqa (hr_dvd a ha)) (dvd_trans hqb (hr_dvd b hb))
      rw [Finset.mem_Ico] at ha hb
      have hq_le : q ≤ 2 * primeHalfGap n - 3 :=
        prime_le_two_mul_halfGap_sub_three_of_dvd_gcd_midpoint_pair hn ha.1 hab hb.2 hq hq_gcd
      omega
    intro j₁ hj₁ j₂ hj₂ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact aux hj₁ hj₂ h
    · exact (aux hj₂ hj₁ h).symm
  refine ⟨hpair, ?_⟩
  intro L hL
  have hgen : ∀ S : Finset ℕ, Set.Pairwise (↑S : Set ℕ) (fun j₁ j₂ ↦ Nat.Coprime (r j₁) (r j₂)) →
      (∀ j ∈ S, r j ∣ L) → (∏ j ∈ S, r j) ∣ L := by
    intro S hS_pair hS_dvd
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has]
      have ha_dvd : r a ∣ L := hS_dvd a (Finset.mem_insert_self a s)
      have hs_dvd : (∏ j ∈ s, r j) ∣ L :=
        ih (hS_pair.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
          (fun j hj ↦ hS_dvd j (Finset.mem_insert_of_mem hj))
      have hcop : Nat.Coprime (r a) (∏ j ∈ s, r j) :=
        Nat.coprime_prod_right_iff.mpr fun j hj ↦
          hS_pair (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hj)
            (fun h ↦ has (h ▸ hj))
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd
  exact hgen _ hpair hL

end Andrica
