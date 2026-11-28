import Andrica.TwosComplementGhostCarryAndMidpointTotient
import Andrica.CototientChasmAndRoughGateway

/-!
# Task `T160` — Contextual Fixed-Point ULP Equivalence, Binary Shell Collars, Equal Midpoint Wings & Cosine Phase Identity

Formalizes the surviving `0`-violation theorems across Directions 2, 3, and 4:
1. `andricaAt_iff_fixedPoint_ulp_lt`:
   In `K`-bit normalized fixed-point coordinates (`u_K = 2^{-K}` on `P, M, Q` vs `(K + 1)`-bit ULP
   `u_{K+1} = 2^{-(K+1)}` on `2M - 1`), `AndricaAt n` holds iff `m - √(p * q) < u_{K+1}` (zero `K`-bit
   rounding ULP error between `√(p * q)` and `m`).
2. `andricaAt_of_top_binary_register_collar` & `andricaAt_of_bottom_binary_register_collar`:
   Inside any `K`-bit register, both the top `111...1_2` collar `(2^K - M - 1)^2 < M` (`Q < 2^K`) and
   the bottom `100...01_2` collar `(M - 2^(K-1) - 1)^2 < M` (`2^(K-1) < P`) unconditionally force `AndricaAt n`.
3. `card_midpoint_left_and_right_wings_eq`:
   Both interior wings `(p_n, M)` and `(M, p_{n+1})` around `primeMidpoint n` have exact equal width
   `primeHalfGap n - 1` for every `n ≥ 1` (eliminating the Landau-prime `p_n = s^2 + 1` right-wing collapse).
4. `midpoint_pair_cos_phase_decomp`:
   Exact algebraic `2M`-complement phase sum/difference decomposition around `M`.
5. `three_mul_sqrt_add_two_le_pair_sub_totient`:
   Square-exclusion-free coupled pair cototient lower bound `3 * s + 2 ≤ (a - φ(a)) + (b - φ(b))`
   for every distinct composite pair `(a, b)` in `counterexampleInterval n` (`11 ≤ p_n`), absorbing
   the unique square `(s + 1)^2` automatically.
-/

namespace Andrica

/-- **T160.1 (Contextual `K`-Bit vs `(K + 1)`-Bit Fixed-Point ULP Equivalence)**:
Normalizing `P, M, Q` by the `K`-bit ULP `u_K = (2 : ℝ)⁻¹ ^ K`, `AndricaAt n` is equivalent to
the normalized geometric mean `√((P * u_K) * (Q * u_K))` lying within one `(K + 1)`-bit ULP
`u_{K+1} = (2 : ℝ)⁻¹ ^ (K + 1)` of `M * u_K` (`∀ n ≥ 1, ∀ K : ℕ`). -/
theorem andricaAt_iff_fixedPoint_ulp_lt {n : ℕ} (hn : 1 ≤ n) (K : ℕ) :
    let uK : ℝ := (2 : ℝ)⁻¹ ^ K
    let uK1 : ℝ := (2 : ℝ)⁻¹ ^ (K + 1)
    AndricaAt n ↔
      (primeMidpoint n : ℝ) * uK -
          Real.sqrt (((nthPrime n : ℝ) * uK) * ((nthPrime (n + 1) : ℝ) * uK)) <
        uK1 := by
  intro uK uK1
  have huK_pos : 0 < uK := by dsimp [uK]; positivity
  have huK1_eq : uK1 = (1 / 2) * uK := by
    dsimp [uK, uK1]
    rw [pow_succ]
    ring
  obtain ⟨hsub, hadd, _⟩ := midpoint_halfGap_and_equal_area_pi_annuli hn
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hP_lt_Q : nthPrime n < nthPrime (n + 1) := nthPrime_lt_succ n
  have h2M_nat : 2 * primeMidpoint n = nthPrime n + nthPrime (n + 1) := by omega
  have hM_real : ((nthPrime n : ℝ) + (nthPrime (n + 1) : ℝ)) / 2 = (primeMidpoint n : ℝ) := by
    have hcast : (2 : ℝ) * (primeMidpoint n : ℝ) = (nthPrime n : ℝ) + (nthPrime (n + 1) : ℝ) := by
      exact_mod_cast h2M_nat
    linarith only [hcast]
  have hsag :
      andricaSagitta n =
        (primeMidpoint n : ℝ) - Real.sqrt ((nthPrime n : ℝ) * (nthPrime (n + 1) : ℝ)) := by
    unfold andricaSagitta
    rw [hM_real]
  have hsqrt_scale :
      Real.sqrt (((nthPrime n : ℝ) * uK) * ((nthPrime (n + 1) : ℝ) * uK)) =
        Real.sqrt ((nthPrime n : ℝ) * (nthPrime (n + 1) : ℝ)) * uK := by
    have hprod :
        ((nthPrime n : ℝ) * uK) * ((nthPrime (n + 1) : ℝ) * uK) =
          ((nthPrime n : ℝ) * (nthPrime (n + 1) : ℝ)) * uK ^ 2 := by ring
    rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_sq huK_pos.le]
  rw [andricaAt_iff_sagitta_lt_half, hsag, hsqrt_scale, huK1_eq]
  have hfactor :
      (primeMidpoint n : ℝ) * uK - Real.sqrt ((nthPrime n : ℝ) * (nthPrime (n + 1) : ℝ)) * uK =
        ((primeMidpoint n : ℝ) - Real.sqrt ((nthPrime n : ℝ) * (nthPrime (n + 1) : ℝ))) * uK := by
    ring
  rw [hfactor]
  exact ⟨fun h ↦ mul_lt_mul_of_pos_right h huK_pos, fun h ↦ lt_of_mul_lt_mul_right h huK_pos.le⟩

/-- **T160.2 (Top `111...1_2` Binary Register Collar Theorem)**:
If `1 ≤ n`, `nthPrime (n + 1) < 2 ^ K`, and `(2 ^ K - primeMidpoint n - 1) ^ 2 < primeMidpoint n`,
then `AndricaAt n` holds unconditionally by the `K`-bit ceiling `Q ≤ 2 ^ K - 1`. -/
theorem andricaAt_of_top_binary_register_collar {n K : ℕ} (hn : 1 ≤ n)
    (hQ : nthPrime (n + 1) < 2 ^ K)
    (hcollar : (2 ^ K - primeMidpoint n - 1) ^ 2 < primeMidpoint n) :
    AndricaAt n := by
  obtain ⟨_, hadd, _⟩ := midpoint_halfGap_and_equal_area_pi_annuli hn
  have hD_le : primeHalfGap n ≤ 2 ^ K - primeMidpoint n - 1 := by omega
  have hD2_le : (primeHalfGap n) ^ 2 ≤ (2 ^ K - primeMidpoint n - 1) ^ 2 :=
    Nat.pow_le_pow_left hD_le 2
  exact (andricaAt_iff_halfGap_sq_lt_midpoint_and_totient hn).1.mpr (lt_of_le_of_lt hD2_le hcollar)

/-- **T160.3 (Bottom `100...01_2` Binary Register Collar Theorem)**:
If `1 ≤ n`, `2 ^ (K - 1) < nthPrime n`, and `(primeMidpoint n - 2 ^ (K - 1) - 1) ^ 2 < primeMidpoint n`,
then `AndricaAt n` holds unconditionally by the `K`-bit floor `2 ^ (K - 1) + 1 ≤ P`. -/
theorem andricaAt_of_bottom_binary_register_collar {n K : ℕ} (hn : 1 ≤ n)
    (hP : 2 ^ (K - 1) < nthPrime n)
    (hcollar : (primeMidpoint n - 2 ^ (K - 1) - 1) ^ 2 < primeMidpoint n) :
    AndricaAt n := by
  obtain ⟨hsub, hadd, _⟩ := midpoint_halfGap_and_equal_area_pi_annuli hn
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hPQ : nthPrime n < nthPrime (n + 1) := nthPrime_lt_succ n
  have hD_le : primeHalfGap n ≤ primeMidpoint n - 2 ^ (K - 1) - 1 := by omega
  have hD2_le : (primeHalfGap n) ^ 2 ≤ (primeMidpoint n - 2 ^ (K - 1) - 1) ^ 2 :=
    Nat.pow_le_pow_left hD_le 2
  exact (andricaAt_iff_halfGap_sq_lt_midpoint_and_totient hn).1.mpr (lt_of_le_of_lt hD2_le hcollar)

/-- **T160.4 (Exact Equal-Wing Midpoint Symmetry)**:
For every `n ≥ 1`, both interior wings `(p_n, M)` and `(M, p_{n+1})` around `M = primeMidpoint n`
have identical cardinality `primeHalfGap n - 1` (never collapsing on Landau primes `p_n = s^2 + 1`). -/
theorem card_midpoint_left_and_right_wings_eq {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Ioo (nthPrime n) (primeMidpoint n)).card = primeHalfGap n - 1 ∧
      (Finset.Ioo (primeMidpoint n) (nthPrime (n + 1))).card = primeHalfGap n - 1 := by
  obtain ⟨hsub, hadd, _⟩ := midpoint_halfGap_and_equal_area_pi_annuli hn
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hPQ : nthPrime n < nthPrime (n + 1) := nthPrime_lt_succ n
  rw [Nat.card_Ioo, Nat.card_Ioo]
  exact ⟨by omega, by omega⟩

/-- **T160.5 (Exact `2M`-Complement Hyperbolic Phase Sum & Difference Decomposition)**:
Pairing `M - j` with its `2M`-complement `M + j` isolates the flat midpoint phase `y / M + y j^2 / (M (M^2 - j^2))`
and the linear cosine frequency `y j / (M^2 - j^2)`. -/
theorem midpoint_pair_cos_phase_decomp {M j : ℝ} (y : ℝ)
    (hM : M ≠ 0) (hm : M - j ≠ 0) (hp : M + j ≠ 0) :
    y / (M - j) + y / (M + j) = 2 * (y / M) + 2 * y * j ^ 2 / (M * (M ^ 2 - j ^ 2)) ∧
      y / (M - j) - y / (M + j) = 2 * y * j / (M ^ 2 - j ^ 2) := by
  have hdiff_ne : M ^ 2 - j ^ 2 ≠ 0 := by
    have hfac : M ^ 2 - j ^ 2 = (M - j) * (M + j) := by ring
    rw [hfac]
    exact mul_ne_zero hm hp
  constructor
  · field_simp [hM, hm, hp, hdiff_ne]
    ring
  · field_simp [hm, hp, hdiff_ne]
    ring

private lemma sub_totient_sq_ge {k : ℕ} (hk : 2 ≤ k) :
    k ≤ k ^ 2 - (k ^ 2).totient := by
  have hsq : (k ^ 2).totient = k * k.totient := by
    rw [sq]
    exact Nat.totient_mul_of_dvd dvd_rfl
  have hlt : k.totient ≤ k - 1 :=
    (Nat.lt_iff_le_pred (by omega)).mp (Nat.totient_lt k (by omega))
  have hmul : k * k.totient ≤ k * (k - 1) := Nat.mul_le_mul_left k hlt
  have hexp : k * (k - 1) + k = k ^ 2 := by
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
    calc
      k * (k - 1) + k = k * (k - 1 + 1) := by ring
      _ = k * k := by rw [hk1]
      _ = k ^ 2 := by ring
  omega

/-- **T160.6 (Square-Exclusion-Free Coupled Pair Cototient Lower Bound)**:
For `11 ≤ nthPrime n` and any two distinct composites `a ≠ b` in `counterexampleInterval n`
(such as midpoint-reflected pairs `(c - j, c + j)`), `(a - φ(a)) + (b - φ(b)) ≥ 3 * ⌊√p_n⌋ + 2`
unconditionally with **no** `(s + 1)^2` square exclusion required. -/
theorem three_mul_sqrt_add_two_le_pair_sub_totient {n a b : ℕ}
    (hp11 : 11 ≤ nthPrime n)
    (ha : a ∈ counterexampleInterval n) (hb : b ∈ counterexampleInterval n)
    (hne : a ≠ b) (hna : ¬ a.Prime) (hnb : ¬ b.Prime) :
    3 * Nat.sqrt (nthPrime n) + 2 ≤ (a - a.totient) + (b - b.totient) := by
  set s := Nat.sqrt (nthPrime n)
  have hs_pos : 1 ≤ s := Nat.le_sqrt'.mpr (by omega)
  have hs1 : 2 ≤ s + 1 := by omega
  have hta : a.totient ≤ a := Nat.totient_le a
  have htb : b.totient ≤ b := Nat.totient_le b
  by_cases ha_sq : a = (s + 1) ^ 2
  · have hb_nsq : b ≠ (s + 1) ^ 2 := fun hb_sq ↦ hne (ha_sq.trans hb_sq.symm)
    have hca : s + 1 ≤ a - a.totient := ha_sq ▸ sub_totient_sq_ge hs1
    have hcb : 2 * s + 1 ≤ b - b.totient :=
      two_mul_sqrt_add_one_le_sub_totient_of_composite hp11 hb hnb hb_nsq
    omega
  · have hca : 2 * s + 1 ≤ a - a.totient :=
      two_mul_sqrt_add_one_le_sub_totient_of_composite hp11 ha hna ha_sq
    by_cases hb_sq : b = (s + 1) ^ 2
    · have hcb : s + 1 ≤ b - b.totient := hb_sq ▸ sub_totient_sq_ge hs1
      omega
    · have hcb : 2 * s + 1 ≤ b - b.totient :=
        two_mul_sqrt_add_one_le_sub_totient_of_composite hp11 hb hnb hb_sq
      omega

end Andrica
