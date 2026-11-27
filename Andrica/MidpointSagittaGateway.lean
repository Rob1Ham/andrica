import Andrica.Equivalences
import Andrica.Asymptotic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Midpoint–Half-Gap Equal-Area `π`-Annuli, Sagitta Identities & Radical-Free `D² < M` Gateway (`T142`)

Formalizes the symmetric midpoint/half-gap `(P, M, Q, D, h)` formulation of consecutive primes
`P = nthPrime n`, `Q = nthPrime (n + 1)`:
- `primeMidpoint n := (P + Q) / 2` (`M`)
- `primeHalfGap n := (Q - P) / 2` (`D`)
- `andricaSagitta n := (P + Q) / 2 - √(P * Q)` (`h = M - √(P Q)`)

Main kernel-verified results:
1. `midpoint_halfGap_and_equal_area_pi_annuli`:
   For all `n ≥ 1`, `M - D = P`, `M + D = Q`, `P * Q = M^2 - D^2`, the concentric circles of radii
   `√P < √M < √Q` bound two equal-area `π`-annuli (`π(M - P) = π D = π(Q - M)`), and their radial
   widths satisfy `√Q - √M < √M - √P`.
2. `two_mul_andricaSagitta_eq_sq` & `primeHalfGap_sq_add_sagitta_sq_eq`:
   Exact identities `2 * h = (√Q - √P)^2` (`∀ n : ℕ`) and `D^2 + h^2 = 2 * M * h` (`∀ n ≥ 1`).
3. `andricaSagitta_lt_primeGap_div_ten` & `andricaSagitta_lt_halfGap_div_five`:
   Unconditional consecutiveness bound `h < (primeGap n / 2) / 5` (`∀ n : ℕ`) and `h < D / 5` (`∀ n ≥ 1`).
4. `totient_nthPrime_mul_succ_eq` & 4-way radical-free equivalence (`∀ n ≥ 1`):
   `AndricaAt n ↔ andricaSagitta n < 1 / 2`
   `↔ (primeHalfGap n) ^ 2 < primeMidpoint n`
   `↔ Nat.sqrt (4 * nthPrime n * nthPrime (n + 1)) = 2 * primeMidpoint n - 1`
   `↔ (primeMidpoint n - 1) * (primeMidpoint n - 2) ≤ Nat.totient (nthPrime n * nthPrime (n + 1))`.
-/

namespace Andrica

/-- Arithmetic midpoint `M = (p_n + p_{n+1}) / 2` of consecutive primes. -/
noncomputable def primeMidpoint (n : ℕ) : ℕ :=
  (nthPrime n + nthPrime (n + 1)) / 2

/-- Half-gap `D = (p_{n+1} - p_n) / 2` of consecutive primes. -/
noncomputable def primeHalfGap (n : ℕ) : ℕ :=
  (nthPrime (n + 1) - nthPrime n) / 2

/-- AM–GM sagitta `h = (p_n + p_{n+1}) / 2 - √(p_n * p_{n+1})`. -/
noncomputable def andricaSagitta (n : ℕ) : ℝ :=
  ((nthPrime n : ℝ) + (nthPrime (n + 1) : ℝ)) / 2 -
    Real.sqrt ((nthPrime n : ℝ) * (nthPrime (n + 1) : ℝ))

theorem odd_nthPrime_of_one_le {n : ℕ} (hn : 1 ≤ n) : Odd (nthPrime n) := by
  have hp0_ge2 : 2 ≤ nthPrime 0 := two_le_nthPrime 0
  have hp0_lt : nthPrime 0 < nthPrime n :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  exact (nthPrime_prime n).odd_of_ne_two (by omega)

private lemma midpoint_halfGap_nat_relations {n : ℕ} (hn : 1 ≤ n) :
    3 ≤ nthPrime n ∧
      1 ≤ primeHalfGap n ∧
      primeHalfGap n + 3 ≤ primeMidpoint n ∧
      2 * primeHalfGap n = primeGap n ∧
      2 * primeMidpoint n = nthPrime n + nthPrime (n + 1) ∧
      primeMidpoint n - primeHalfGap n = nthPrime n ∧
      primeMidpoint n + primeHalfGap n = nthPrime (n + 1) := by
  have hp0_ge2 : 2 ≤ nthPrime 0 := two_le_nthPrime 0
  have hp0_lt : nthPrime 0 < nthPrime n :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  have hlt : nthPrime n < nthPrime (n + 1) := nthPrime_lt_succ n
  rcases odd_nthPrime_of_one_le hn with ⟨a, ha⟩
  rcases odd_nthPrime_of_one_le (by omega : 1 ≤ n + 1) with ⟨b, hb⟩
  unfold primeMidpoint primeHalfGap primeGap
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **T142.1 (Equal-Area `π`-Annuli & Unequal Radial Widths)**:
For every `n ≥ 1`, `M = primeMidpoint n` and `D = primeHalfGap n` satisfy `M - D = p_n`,
`M + D = p_{n+1}`, `p_n * p_{n+1} = M^2 - D^2`, equal `π`-annulus areas `π(M - p_n) = π D = π(p_{n+1} - M)`,
and strict radial width asymmetry `√p_{n+1} - √M < √M - √p_n`. -/
theorem midpoint_halfGap_and_equal_area_pi_annuli {n : ℕ} (hn : 1 ≤ n) :
    primeMidpoint n - primeHalfGap n = nthPrime n ∧
      primeMidpoint n + primeHalfGap n = nthPrime (n + 1) ∧
      nthPrime n * nthPrime (n + 1) = (primeMidpoint n) ^ 2 - (primeHalfGap n) ^ 2 ∧
      Real.pi * ((primeMidpoint n : ℝ) - (nthPrime n : ℝ)) = Real.pi * (primeHalfGap n : ℝ) ∧
      Real.pi * ((nthPrime (n + 1) : ℝ) - (primeMidpoint n : ℝ)) = Real.pi * (primeHalfGap n : ℝ) ∧
      Real.sqrt (nthPrime (n + 1) : ℝ) - Real.sqrt (primeMidpoint n : ℝ) <
        Real.sqrt (primeMidpoint n : ℝ) - Real.sqrt (nthPrime n : ℝ) := by
  rcases midpoint_halfGap_nat_relations hn with ⟨hp3, hD1, hDM, _, _, hsub, hadd⟩
  set P := nthPrime n
  set Q := nthPrime (n + 1)
  set M := primeMidpoint n
  set D := primeHalfGap n
  have hPQ : P * Q = M ^ 2 - D ^ 2 := by
    have hDM_le : D ≤ M := by omega
    have hD2_le : D ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hDM_le 2
    zify [hDM_le, hD2_le] at hsub hadd ⊢
    rw [← hsub, ← hadd]
    ring
  have hM_sub_P : (M : ℝ) - (P : ℝ) = (D : ℝ) := by
    have : M = P + D := by omega
    push_cast [this]
    ring
  have hQ_sub_M : (Q : ℝ) - (M : ℝ) = (D : ℝ) := by
    have : Q = M + D := by omega
    push_cast [this]
    ring
  refine ⟨hsub, hadd, hPQ, by rw [hM_sub_P], by rw [hQ_sub_M], ?_⟩
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hden1_pos : 0 < Real.sqrt (M : ℝ) + Real.sqrt (P : ℝ) := by positivity
  have hden2_pos : 0 < Real.sqrt (Q : ℝ) + Real.sqrt (M : ℝ) := by positivity
  have hsqP_lt_Q : Real.sqrt (P : ℝ) < Real.sqrt (Q : ℝ) :=
    Real.sqrt_lt_sqrt hP_pos.le (by exact_mod_cast (by omega : P < Q))
  have h_id1 :
      Real.sqrt (M : ℝ) - Real.sqrt (P : ℝ) =
        (D : ℝ) / (Real.sqrt (M : ℝ) + Real.sqrt (P : ℝ)) := by
    rw [eq_div_iff hden1_pos.ne']
    calc
      (Real.sqrt (M : ℝ) - Real.sqrt (P : ℝ)) * (Real.sqrt (M : ℝ) + Real.sqrt (P : ℝ))
          = Real.sqrt (M : ℝ) ^ 2 - Real.sqrt (P : ℝ) ^ 2 := by ring
      _ = (M : ℝ) - (P : ℝ) := by rw [Real.sq_sqrt hM_pos.le, Real.sq_sqrt hP_pos.le]
      _ = (D : ℝ) := hM_sub_P
  have h_id2 :
      Real.sqrt (Q : ℝ) - Real.sqrt (M : ℝ) =
        (D : ℝ) / (Real.sqrt (Q : ℝ) + Real.sqrt (M : ℝ)) := by
    rw [eq_div_iff hden2_pos.ne']
    calc
      (Real.sqrt (Q : ℝ) - Real.sqrt (M : ℝ)) * (Real.sqrt (Q : ℝ) + Real.sqrt (M : ℝ))
          = Real.sqrt (Q : ℝ) ^ 2 - Real.sqrt (M : ℝ) ^ 2 := by ring
      _ = (Q : ℝ) - (M : ℝ) := by rw [Real.sq_sqrt hQ_pos.le, Real.sq_sqrt hM_pos.le]
      _ = (D : ℝ) := hQ_sub_M
  rw [h_id2, h_id1]
  exact div_lt_div_of_pos_left hD_pos hden1_pos (by linarith)

/-- **T142.2a**: Exact root-gap square identity `2 * h = (√p_{n+1} - √p_n)^2` for all `n : ℕ`. -/
theorem two_mul_andricaSagitta_eq_sq (n : ℕ) :
    2 * andricaSagitta n = (andricaDiff n) ^ 2 := by
  unfold andricaSagitta andricaDiff
  have hP0 : (0 : ℝ) ≤ (nthPrime n : ℝ) := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ (nthPrime (n + 1) : ℝ) := Nat.cast_nonneg _
  have hmul :
      Real.sqrt (nthPrime (n + 1) : ℝ) * Real.sqrt (nthPrime n : ℝ) =
        Real.sqrt ((nthPrime n : ℝ) * (nthPrime (n + 1) : ℝ)) := by
    rw [← Real.sqrt_mul hQ0, mul_comm]
  rw [sub_sq, Real.sq_sqrt hQ0, Real.sq_sqrt hP0]
  linear_combination 2 * hmul

/-- **T142.2b**: Exact intersecting-chord / sagitta equation `D^2 + h^2 = 2 * M * h` for all `n ≥ 1`. -/
theorem primeHalfGap_sq_add_sagitta_sq_eq {n : ℕ} (hn : 1 ≤ n) :
    (primeHalfGap n : ℝ) ^ 2 + (andricaSagitta n) ^ 2 =
      2 * (primeMidpoint n : ℝ) * andricaSagitta n := by
  rcases midpoint_halfGap_nat_relations hn with ⟨_, _, hDM, _, h2M, _, _⟩
  have hPQ := (midpoint_halfGap_and_equal_area_pi_annuli hn).2.2.1
  set P := nthPrime n
  set Q := nthPrime (n + 1)
  set M := primeMidpoint n
  set D := primeHalfGap n
  have hM_real : ((P : ℝ) + (Q : ℝ)) / 2 = (M : ℝ) := by
    have hcast : (2 : ℝ) * (M : ℝ) = (P : ℝ) + (Q : ℝ) := by exact_mod_cast h2M
    linarith
  have hPQ_real : (P : ℝ) * (Q : ℝ) = (M : ℝ) ^ 2 - (D : ℝ) ^ 2 := by
    have hD2_le : D ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega : D ≤ M) 2
    have hcast : ((P * Q : ℕ) : ℝ) = (((M ^ 2 - D ^ 2 : ℕ) : ℝ)) := by rw [hPQ]
    rw [Nat.cast_mul, Nat.cast_sub hD2_le, Nat.cast_pow, Nat.cast_pow] at hcast
    exact hcast
  have hPQ_nonneg : (0 : ℝ) ≤ (P : ℝ) * (Q : ℝ) := by positivity
  have hsag : andricaSagitta n = (M : ℝ) - Real.sqrt ((P : ℝ) * (Q : ℝ)) := by
    unfold andricaSagitta
    dsimp [P, Q]
    rw [hM_real]
  rw [hsag]
  set r := Real.sqrt ((P : ℝ) * (Q : ℝ))
  have hr_sq : r ^ 2 = (M : ℝ) ^ 2 - (D : ℝ) ^ 2 := by
    dsimp [r]
    rw [Real.sq_sqrt hPQ_nonneg, hPQ_real]
  linear_combination hr_sq

/-- **T142.3 (Unconditional Consecutiveness Bound `h < D / 5`)**:
For every `n : ℕ`, Bertrand's postulate (`p_{n+1} < 2 p_n`) forces
`25 p_n p_{n+1} - (3 p_n + 2 p_{n+1})^2 = (p_{n+1} - p_n)(9 p_n - 4 p_{n+1}) > 0`, proving
`andricaSagitta n < ((primeGap n : ℝ) / 2) / 5` (and for `n ≥ 1`, `andricaSagitta n < (primeHalfGap n : ℝ) / 5`). -/
theorem andricaSagitta_lt_primeGap_div_ten (n : ℕ) :
    andricaSagitta n < ((primeGap n : ℝ) / 2) / 5 := by
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (nthPrime n) (by omega)
  have hnot : ¬ Nat.Prime (2 * nthPrime n) := Nat.not_prime_mul (by decide) (by omega)
  have hlt2 : q < 2 * nthPrime n := lt_of_le_of_ne hle (fun heq ↦ hnot (heq ▸ hq))
  have hsucc_le : nthPrime (n + 1) ≤ q :=
    (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq).mpr hlt
  have hsucc_lt : nthPrime (n + 1) < 2 * nthPrime n := lt_of_le_of_lt hsucc_le hlt2
  have hP_pos : (0 : ℝ) < (nthPrime n : ℝ) := by exact_mod_cast (by omega : 0 < nthPrime n)
  have hPQ_lt : (nthPrime n : ℝ) < (nthPrime (n + 1) : ℝ) := by exact_mod_cast nthPrime_lt_succ n
  have hQ_lt_2P : (nthPrime (n + 1) : ℝ) < 2 * (nthPrime n : ℝ) := by exact_mod_cast hsucc_lt
  set P : ℝ := (nthPrime n : ℝ)
  set Q : ℝ := (nthPrime (n + 1) : ℝ)
  have hpoly : ((3 * P + 2 * Q) / 5) ^ 2 < P * Q := by
    have hfac : P * Q - ((3 * P + 2 * Q) / 5) ^ 2 = (Q - P) * (9 * P - 4 * Q) / 25 := by ring
    have hpos : 0 < (Q - P) * (9 * P - 4 * Q) / 25 := by nlinarith only [hP_pos, hPQ_lt, hQ_lt_2P]
    linarith only [hfac, hpos]
  have hsqrt_gt : (3 * P + 2 * Q) / 5 < Real.sqrt (P * Q) :=
    (Real.lt_sqrt (by positivity)).mpr hpoly
  have hgap : (primeGap n : ℝ) = Q - P := by
    unfold primeGap
    dsimp [P, Q]
    rw [Nat.cast_sub (nthPrime_lt_succ n).le]
  have hsag : andricaSagitta n = (P + Q) / 2 - Real.sqrt (P * Q) := by
    unfold andricaSagitta
    rfl
  rw [hsag, hgap]
  linarith only [hsqrt_gt]

theorem andricaSagitta_lt_halfGap_div_five {n : ℕ} (hn : 1 ≤ n) :
    andricaSagitta n < (primeHalfGap n : ℝ) / 5 := by
  rcases midpoint_halfGap_nat_relations hn with ⟨_, _, _, h2D, _, _, _⟩
  have h := andricaSagitta_lt_primeGap_div_ten n
  have hcast : (primeGap n : ℝ) = 2 * (primeHalfGap n : ℝ) := by exact_mod_cast h2D.symm
  rw [hcast] at h
  linarith

/-- **T142.4a (Exact Euler Totient of `p_n * p_{n+1}` in Midpoint–Half-Gap Coordinates)**:
For `n ≥ 1`, `φ(p_n * p_{n+1}) = (M - 1)^2 - D^2`. -/
theorem totient_nthPrime_mul_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    Nat.totient (nthPrime n * nthPrime (n + 1)) =
      (primeMidpoint n - 1) ^ 2 - (primeHalfGap n) ^ 2 := by
  rcases midpoint_halfGap_nat_relations hn with ⟨_, hD1, hDM, _, _, hsub, hadd⟩
  have hcop : Nat.Coprime (nthPrime n) (nthPrime (n + 1)) :=
    (Nat.coprime_primes (nthPrime_prime n) (nthPrime_prime (n + 1))).mpr (nthPrime_lt_succ n).ne
  rw [Nat.totient_mul hcop, Nat.totient_prime (nthPrime_prime n),
    Nat.totient_prime (nthPrime_prime (n + 1)), ← hsub, ← hadd]
  set M := primeMidpoint n
  set D := primeHalfGap n
  have hMD1 : 1 ≤ M - D := by omega
  have hDM_le : D ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hMD_pos : 1 ≤ M + D := by omega
  have hD_le_M1 : D ^ 2 ≤ (M - 1) ^ 2 := Nat.pow_le_pow_left (by omega : D ≤ M - 1) 2
  zify [hMD1, hDM_le, hM1, hMD_pos, hD_le_M1]
  ring

/-- **T142.4b (All-`n` Sagitta `h < 1 / 2` Equivalence)**: `AndricaAt n ↔ andricaSagitta n < 1 / 2`. -/
theorem andricaAt_iff_sagitta_lt_half (n : ℕ) :
    AndricaAt n ↔ andricaSagitta n < 1 / 2 := by
  unfold AndricaAt
  have hpos : 0 < andricaDiff n := andricaDiff_pos n
  have h2 := two_mul_andricaSagitta_eq_sq n
  constructor
  · intro hlt
    have hsq : (andricaDiff n) ^ 2 < 1 := by nlinarith only [hpos, hlt]
    linarith only [h2, hsq]
  · intro hsag
    have hsq : (andricaDiff n) ^ 2 < 1 := by linarith only [h2, hsag]
    nlinarith only [hpos, hsq]

/-- **T142.4c (4-Way Radical-Free Midpoint, Binary Rounding Carry & Totient Gateway for `n ≥ 1`)**:
For every `n ≥ 1`:
1. `AndricaAt n ↔ (primeHalfGap n) ^ 2 < primeMidpoint n` (`D^2 < M`, zero radicals and zero floors),
2. `AndricaAt n ↔ Nat.sqrt (4 * nthPrime n * nthPrime (n + 1)) = 2 * primeMidpoint n - 1` (`+1` binary rounding carry),
3. `AndricaAt n ↔ (primeMidpoint n - 1) * (primeMidpoint n - 2) ≤ Nat.totient (nthPrime n * nthPrime (n + 1))`. -/
theorem andricaAt_iff_halfGap_sq_lt_midpoint_and_totient {n : ℕ} (hn : 1 ≤ n) :
    (AndricaAt n ↔ (primeHalfGap n) ^ 2 < primeMidpoint n) ∧
      (AndricaAt n ↔
        Nat.sqrt (4 * nthPrime n * nthPrime (n + 1)) = 2 * primeMidpoint n - 1) ∧
      (AndricaAt n ↔
        (primeMidpoint n - 1) * (primeMidpoint n - 2) ≤
          Nat.totient (nthPrime n * nthPrime (n + 1))) := by
  rcases midpoint_halfGap_nat_relations hn with ⟨_, hD1, hDM, h2D, _, hsub, _⟩
  have hPQ := (midpoint_halfGap_and_equal_area_pi_annuli hn).2.2.1
  have htot := totient_nthPrime_mul_succ_eq hn
  set P := nthPrime n
  set Q := nthPrime (n + 1)
  set M := primeMidpoint n
  set D := primeHalfGap n
  have h1 : AndricaAt n ↔ D ^ 2 < M := by
    rw [andricaAt_iff_gap_sq, ← h2D, show nthPrime n = M - D from hsub.symm]
    have h2D_ge1 : 1 ≤ 2 * D := by omega
    have hDM_le : D ≤ M := by omega
    zify [h2D_ge1, hDM_le]
    constructor <;> intro h <;> nlinarith only [h]
  have h2 : D ^ 2 < M ↔ Nat.sqrt (4 * P * Q) = 2 * M - 1 := by
    have h4PQ : 4 * P * Q + 4 * D ^ 2 = (2 * M) ^ 2 := by
      have hD2_le : D ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega : D ≤ M) 2
      have hmul : P * Q = M ^ 2 - D ^ 2 := hPQ
      zify [hD2_le] at hmul ⊢
      linarith only [hmul]
    have hlt_2M : 4 * P * Q < (2 * M - 1 + 1) ^ 2 := by
      have heq2M : 2 * M - 1 + 1 = 2 * M := by omega
      rw [heq2M]
      have hD2_pos : 0 < 4 * D ^ 2 := by positivity
      omega
    have hsqrt_le : Nat.sqrt (4 * P * Q) ≤ 2 * M - 1 :=
      Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr hlt_2M)
    constructor
    · intro hDM_lt
      have hge : (2 * M - 1) ^ 2 ≤ 4 * P * Q := by
        zify [show 1 ≤ 2 * M by omega]
        zify at h4PQ hDM_lt
        nlinarith only [h4PQ, hDM_lt]
      have hle_sqrt : 2 * M - 1 ≤ Nat.sqrt (4 * P * Q) := Nat.le_sqrt'.mpr hge
      omega
    · intro heq
      have hge : (2 * M - 1) ^ 2 ≤ 4 * P * Q := by
        rw [← heq]
        exact Nat.sqrt_le' (4 * P * Q)
      zify [show 1 ≤ 2 * M by omega] at hge
      zify at h4PQ ⊢
      nlinarith only [hge, h4PQ]
  have h3 : D ^ 2 < M ↔ (M - 1) * (M - 2) ≤ Nat.totient (P * Q) := by
    rw [htot]
    have hM4 : 4 ≤ M := by omega
    have hM_le_sq : M ≤ (M - 1) ^ 2 := by
      zify [show 1 ≤ M by omega] at hM4 ⊢
      nlinarith only [hM4]
    constructor
    · intro hlt
      have hle : D ^ 2 ≤ (M - 1) ^ 2 := le_trans hlt.le hM_le_sq
      zify [hle, show 1 ≤ M by omega, show 2 ≤ M by omega]
      zify at hlt
      nlinarith only [hlt]
    · intro hle
      by_cases hD2 : D ^ 2 ≤ (M - 1) ^ 2
      · zify [hD2, show 1 ≤ M by omega, show 2 ≤ M by omega] at hle
        zify
        nlinarith only [hle]
      · have hzero : (M - 1) ^ 2 - D ^ 2 = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hD2)
        rw [hzero] at hle
        have : 0 < (M - 1) * (M - 2) := Nat.mul_pos (by omega) (by omega)
        omega
  exact ⟨h1, h1.trans h2, h1.trans h3⟩

end Andrica
