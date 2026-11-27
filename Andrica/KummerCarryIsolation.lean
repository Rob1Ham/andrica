import Andrica.HyperbolicBinomialEquiv
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Task `T46` — Unconditional `O(p_n^{1/3} log p_n)` Kummer Higher-Carry Bound & First-Carry Isolation

Isolated Neon proof task (`Andrica/Tasks/T46_KummerCarryIsolation.lean`).
Proves that in the exact hyperbolic binomial–Chebyshev equivalence `T40e`
(`andricaAt_iff_carry_add_cofactor_lt_log_andricaBinom`), all higher-power Kummer carries (`q^j` with
`j ≥ 2`, `q ≤ andricaSpan n`) contribute at most `8 * p_n^(1/3) * log (2 * p_n) = o(√p_n)`
unconditionally for every `nthPrime n ≥ 100`, isolating the binary first-digit base-`q` carry sum!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- First-digit base-`q` Kummer carry sum across primes `q ≤ andricaSpan n`: each prime `q`
contributes `((counterexampleUpper n / q) - (nthPrime n / q) - (andricaSpan n / q)) * log q`,
where the integer coefficient lies in `{0, 1}`. -/
noncomputable def andricaFirstCarrySum (n : ℕ) : ℝ :=
  ∑ q ∈ Nat.primesLE (andricaSpan n),
    (((counterexampleUpper n / q) - (nthPrime n / q) - (andricaSpan n / q) : ℕ) : ℝ) *
      Real.log (q : ℝ)

private lemma counterexampleUpper_eq_add_andricaSpan (n : ℕ) :
    counterexampleUpper n = nthPrime n + andricaSpan n := by
  rw [counterexampleUpper_eq]
  unfold andricaSpan
  omega

private lemma kummer_inj_aux {p H N d a b : ℕ}
    (hN : N = p + H) (hH : H = 1 + Nat.sqrt (4 * p))
    (hd : 1 ≤ d) (ha_pos : 0 < a) (hpa : p / a ^ 2 < d) (hdb : d * b ^ 2 ≤ N) (hab : a < b) :
    False := by
  have hp_lt_da2 : p < d * a ^ 2 := by
    have hdm := Nat.div_add_mod p (a ^ 2)
    have hmod : p % a ^ 2 < a ^ 2 := Nat.mod_lt p (pow_pos ha_pos 2)
    have hmul_le : a ^ 2 * (p / a ^ 2 + 1) ≤ a ^ 2 * d := Nat.mul_le_mul_left (a ^ 2) hpa
    nlinarith
  have h4p_lt : 4 * p < (2 * d * a) ^ 2 := by
    have h1 : 4 * p < 4 * d * a ^ 2 := by nlinarith
    have h2 : 4 * d * a ^ 2 ≤ 4 * d ^ 2 * a ^ 2 := by nlinarith
    nlinarith
  have hsqrt_lt : Nat.sqrt (4 * p) < 2 * d * a := Nat.sqrt_lt'.mpr h4p_lt
  have hH_le : H ≤ 2 * d * a := by omega
  have hab1 : a + 1 ≤ b := hab
  have hsq_le : (a + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab1 2
  have hda1_le : d * (a + 1) ^ 2 ≤ d * b ^ 2 := Nat.mul_le_mul_left d hsq_le
  nlinarith

private lemma kummer_rpow_bound {p H N B : ℕ}
    (hp100 : 100 ≤ p) (hH_pos : 0 < H) (hN_lt_2p : N < 2 * p)
    (h4p_lt_H2 : 4 * p < H ^ 2) (hH2_le_9p : H ^ 2 ≤ 9 * p)
    (hB_lt : (B : ℝ) < (H : ℝ) ^ ((2 : ℝ) / 3) + 1)
    (hB1_3_gt_H2 : (H : ℝ) ^ 2 < ((B + 1 : ℕ) : ℝ) ^ 3) :
    (B : ℝ) + ((N / (B + 1) ^ 2 : ℕ) : ℝ) ≤ 8 * (p : ℝ) ^ ((1 : ℝ) / 3) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hH_posR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
  have hx_nonneg : (0 : ℝ) ≤ (H : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have hx3 : ((H : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (H : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast ((H : ℝ) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hH_posR.le]
    norm_num
  have hp13_3 : ((p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (p : ℝ) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hp_pos.le]
    norm_num
  have hp23_3 : ((p : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (p : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hp_pos.le]
    norm_num
  have hx_le : (H : ℝ) ^ ((2 : ℝ) / 3) ≤ 3 * (p : ℝ) ^ ((1 : ℝ) / 3) := by
    have hpow3 : ((H : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 ≤ (3 * (p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
      rw [hx3]
      have h3p : (3 * (p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 27 * ((p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by ring
      rw [h3p, hp13_3]
      have hH2R : (H : ℝ) ^ 2 ≤ 9 * (p : ℝ) := by exact_mod_cast hH2_le_9p
      linarith
    exact (pow_le_pow_iff_left₀ hx_nonneg (by positivity) (by norm_num)).mp hpow3
  have h1_le_p13 : (1 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 3) := by
    have hpow3 : (1 : ℝ) ^ 3 ≤ ((p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
      rw [hp13_3]
      norm_num
      exact_mod_cast (by omega : 1 ≤ p)
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).mp hpow3
  have hB_bound : (B : ℝ) ≤ 4 * (p : ℝ) ^ ((1 : ℝ) / 3) := by linarith
  have hB1_sq_ge : 2 * (p : ℝ) ^ ((2 : ℝ) / 3) ≤ ((B + 1 : ℕ) : ℝ) ^ 2 := by
    have h4pR : 4 * (p : ℝ) < (H : ℝ) ^ 2 := by exact_mod_cast h4p_lt_H2
    have hpow3 : (2 * (p : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 ≤ ((((B + 1 : ℕ) : ℝ) ^ 2)) ^ 3 := by
      have hlhs : (2 * (p : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 8 * ((p : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 := by ring
      rw [hlhs, hp23_3]
      have hrhs : ((((B + 1 : ℕ) : ℝ) ^ 2)) ^ 3 = ((((B + 1 : ℕ) : ℝ)) ^ 3) ^ 2 := by ring
      rw [hrhs]
      have h1 : (4 * (p : ℝ)) ^ 2 ≤ ((H : ℝ) ^ 2) ^ 2 := by nlinarith
      have h2 : ((H : ℝ) ^ 2) ^ 2 ≤ ((((B + 1 : ℕ) : ℝ)) ^ 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hB1_3_gt_H2.le 2
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hpow3
  have hdiv_bound : ((N / (B + 1) ^ 2 : ℕ) : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 3) := by
    have hmul_le_N : (N / (B + 1) ^ 2) * (B + 1) ^ 2 ≤ N := Nat.div_mul_le_self N ((B + 1) ^ 2)
    have hmul_le_2pR : ((N / (B + 1) ^ 2 : ℕ) : ℝ) * (((B + 1 : ℕ) : ℝ) ^ 2) ≤ 2 * (p : ℝ) := by
      have h1 : ((N / (B + 1) ^ 2 : ℕ) : ℝ) * (((B + 1 : ℕ) : ℝ) ^ 2) ≤ (N : ℝ) := by
        exact_mod_cast hmul_le_N
      have h2 : (N : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hN_lt_2p.le
      linarith
    have h2p_eq : (p : ℝ) ^ ((1 : ℝ) / 3) * (2 * (p : ℝ) ^ ((2 : ℝ) / 3)) = 2 * (p : ℝ) := by
      have hadd : (p : ℝ) ^ ((1 : ℝ) / 3) * (p : ℝ) ^ ((2 : ℝ) / 3) = (p : ℝ) := by
        rw [← Real.rpow_add hp_pos]
        norm_num
      linarith
    have hmul_le_2 : ((N / (B + 1) ^ 2 : ℕ) : ℝ) * (2 * (p : ℝ) ^ ((2 : ℝ) / 3)) ≤
        (p : ℝ) ^ ((1 : ℝ) / 3) * (2 * (p : ℝ) ^ ((2 : ℝ) / 3)) := by
      calc
        ((N / (B + 1) ^ 2 : ℕ) : ℝ) * (2 * (p : ℝ) ^ ((2 : ℝ) / 3))
            ≤ ((N / (B + 1) ^ 2 : ℕ) : ℝ) * (((B + 1 : ℕ) : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hB1_sq_ge (Nat.cast_nonneg _)
        _ ≤ 2 * (p : ℝ) := hmul_le_2pR
        _ = (p : ℝ) ^ ((1 : ℝ) / 3) * (2 * (p : ℝ) ^ ((2 : ℝ) / 3)) := h2p_eq.symm
    exact le_of_mul_le_mul_right hmul_le_2 (by positivity)
  have h0 : 0 ≤ (p : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  linarith

/-- **T46.1**: For every `n : ℕ` and prime `q`, the first-digit carry `(N / q) - (p / q) - (H / q)`
lies in `{0, 1}` (`≤ 1`) and is bounded above by `(andricaBinom n).factorization q`. -/
theorem firstCarry_le_one_and_le_factorization (n : ℕ) {q : ℕ} (hq : Nat.Prime q) :
    (counterexampleUpper n / q) - (nthPrime n / q) - (andricaSpan n / q) ≤ 1 ∧
      (counterexampleUpper n / q) - (nthPrime n / q) - (andricaSpan n / q) ≤
        (andricaBinom n).factorization q := by
  set p := nthPrime n
  set H := andricaSpan n
  have hN : counterexampleUpper n = p + H := counterexampleUpper_eq_add_andricaSpan n
  have hdiv : (p + H) / q = p / q + H / q + if q ≤ p % q + H % q then 1 else 0 :=
    Nat.add_div hq.pos
  rw [hN, hdiv]
  refine ⟨?_, ?_⟩
  · split_ifs <;> omega
  · unfold andricaBinom
    rw [hN, Nat.factorization_choose' hq (Nat.lt_add_one (Nat.log q (p + H)))]
    split_ifs with hcarry
    · have hle_sum : q ≤ p + H := by
        have hp_mod : p % q ≤ p := Nat.mod_le p q
        have hH_mod : H % q ≤ H := Nat.mod_le H q
        omega
      have hlog_pos : 0 < Nat.log q (p + H) := Nat.log_pos hq.one_lt hle_sum
      have hmem : 1 ∈ (Finset.Ico 1 (Nat.log q (p + H) + 1)).filter
          (fun i ↦ q ^ i ≤ H % q ^ i + p % q ^ i) := by
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨le_rfl, by omega⟩, ?_⟩
        rw [pow_one]
        omega
      have hcard_pos : 0 < ((Finset.Ico 1 (Nat.log q (p + H) + 1)).filter
          (fun i ↦ q ^ i ≤ H % q ^ i + p % q ^ i)).card :=
        Finset.card_pos.mpr ⟨1, hmem⟩
      omega
    · omega

/-- **T46.2 (Unconditional `O(p_n^{1/3} log p_n)` Higher-Power Kummer Carry Bound)**:
Splits primes `q ≤ H = andricaSpan n` at `B = Nat.ceil ((H : ℝ) ^ (2 / 3 : ℝ))`:
- For `q ≤ B`: `v_q * log q ≤ log (counterexampleUpper n)`, contributing `≤ B * log (2 * p_n)`.
- For `B < q ≤ H`: `q^3 > counterexampleUpper n` and `q^2 > H`, so `v_q - c_1(q) ≤ 1`, and
  `v_q - c_1(q) = 1` iff `q^2` divides a unique `m = d * q^2 ∈ counterexampleInterval n` with
  `1 ≤ d ≤ counterexampleUpper n / (B + 1)^2`, where each `d` determines at most one `q`! -/
theorem carry_sub_firstCarry_le_rpow_one_third {n : ℕ} (hp100 : 100 ≤ nthPrime n) :
    0 ≤ (∑ q ∈ Nat.primesLE (andricaSpan n),
          ((andricaBinom n).factorization q : ℝ) * Real.log (q : ℝ)) -
        andricaFirstCarrySum n ∧
      (∑ q ∈ Nat.primesLE (andricaSpan n),
          ((andricaBinom n).factorization q : ℝ) * Real.log (q : ℝ)) -
        andricaFirstCarrySum n ≤
      8 * (nthPrime n : ℝ) ^ ((1 : ℝ) / 3) * Real.log (2 * (nthPrime n : ℝ)) := by
  set p := nthPrime n
  set H := andricaSpan n
  set N := counterexampleUpper n
  set v : ℕ → ℕ := fun q ↦ (andricaBinom n).factorization q
  set c₁ : ℕ → ℕ := fun q ↦ (N / q) - (p / q) - (H / q)
  have hN_eq : N = p + H := counterexampleUpper_eq_add_andricaSpan n
  have hH_eq : H = 1 + Nat.sqrt (4 * p) := andricaSpan_eq_one_add_natSqrt n
  have hH_ge21 : 21 ≤ H := by
    have hs : 20 ≤ Nat.sqrt (4 * p) := Nat.le_sqrt'.mpr (by omega)
    omega
  have hH_lt_p : H < p := by
    have hsq : 4 * p < (p - 1) ^ 2 := by
      zify [show 1 ≤ p by omega]
      nlinarith
    have hsqrt : Nat.sqrt (4 * p) < p - 1 := Nat.sqrt_lt'.mpr hsq
    omega
  have hN_lt_2p : N < 2 * p := by omega
  have h4p_lt_H2 : 4 * p < H ^ 2 := by
    have h4p : 4 * p < (Nat.sqrt (4 * p) + 1) ^ 2 := Nat.lt_succ_sqrt' (4 * p)
    rw [hH_eq, add_comm]
    exact h4p
  have hN_lt_H2 : N < H ^ 2 := by omega
  have hH2_le_9p : H ^ 2 ≤ 9 * p := by
    set s := Nat.sqrt (4 * p)
    have hs_sq : s ^ 2 ≤ 4 * p := Nat.sqrt_le' (4 * p)
    have h2s_le : 1 + 2 * s ≤ 5 * p := by
      by_contra hlt
      push Not at hlt
      have h1 : 5 * p ≤ 2 * s := by omega
      nlinarith
    rw [hH_eq]
    nlinarith
  have hdiff_eq : (∑ q ∈ Nat.primesLE H, (v q : ℝ) * Real.log (q : ℝ)) - andricaFirstCarrySum n =
      ∑ q ∈ Nat.primesLE H, ((v q - c₁ q : ℕ) : ℝ) * Real.log (q : ℝ) := by
    unfold andricaFirstCarrySum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqp : Nat.Prime q := (Nat.mem_primesLE.mp hq).2
    have hle : c₁ q ≤ v q := (firstCarry_le_one_and_le_factorization n hqp).2
    rw [← sub_mul, Nat.cast_sub hle]
  have hnonneg : 0 ≤ (∑ q ∈ Nat.primesLE H, (v q : ℝ) * Real.log (q : ℝ)) -
      andricaFirstCarrySum n := by
    rw [hdiff_eq]
    refine Finset.sum_nonneg fun q hq ↦ ?_
    have hqp : Nat.Prime q := (Nat.mem_primesLE.mp hq).2
    exact mul_nonneg (Nat.cast_nonneg _) hqp.log_pos.le
  refine ⟨hnonneg, ?_⟩
  rw [hdiff_eq]
  have hHR_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  set x : ℝ := (H : ℝ) ^ ((2 : ℝ) / 3)
  set B : ℕ := Nat.ceil x
  have hx_nonneg : 0 ≤ x := by positivity
  have hB_le : x ≤ (B : ℝ) := Nat.le_ceil x
  have hB_lt : (B : ℝ) < x + 1 := Nat.ceil_lt_add_one_of_gt_neg_one (by linarith)
  have hx3 : x ^ 3 = (H : ℝ) ^ 2 := by
    change ((H : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (H : ℝ) ^ 2
    rw [← Real.rpow_natCast ((H : ℝ) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hHR_pos.le]
    norm_num
  have hB1_gt_x : x < ((B + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hB1_3_gt_H2 : (H : ℝ) ^ 2 < (((B + 1 : ℕ) : ℝ)) ^ 3 := by
    rw [← hx3]
    exact pow_lt_pow_left₀ hB1_gt_x hx_nonneg (by norm_num)
  have hH_lt_B1_sq : H < (B + 1) ^ 2 := by
    have hHR_gt1 : (1 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 1 < H)
    have hH3_lt_H4 : (H : ℝ) ^ 3 < (H : ℝ) ^ 4 := by
      calc
        (H : ℝ) ^ 3 = (H : ℝ) ^ 3 * 1 := (mul_one _).symm
        _ < (H : ℝ) ^ 3 * (H : ℝ) := mul_lt_mul_of_pos_left hHR_gt1 (by positivity)
        _ = (H : ℝ) ^ 4 := by ring
    have hpow6 : (H : ℝ) ^ 3 < ((((B + 1 : ℕ) : ℝ) ^ 2)) ^ 3 := by
      calc
        (H : ℝ) ^ 3 < (H : ℝ) ^ 4 := hH3_lt_H4
        _ = ((H : ℝ) ^ 2) ^ 2 := by ring
        _ < ((((B + 1 : ℕ) : ℝ)) ^ 3) ^ 2 :=
            pow_lt_pow_left₀ hB1_3_gt_H2 (by positivity) (by norm_num)
        _ = ((((B + 1 : ℕ) : ℝ) ^ 2)) ^ 3 := by ring
    have hltR : (H : ℝ) < (((B + 1 : ℕ) : ℝ) ^ 2) :=
      (pow_lt_pow_iff_left₀ hHR_pos.le (by positivity) (by norm_num)).mp hpow6
    exact_mod_cast hltR
  have hN_lt_B1_3 : N < (B + 1) ^ 3 := by
    have hH2_lt : H ^ 2 < (B + 1) ^ 3 := by exact_mod_cast hB1_3_gt_H2
    omega
  have hlog2p_nonneg : 0 ≤ Real.log (2 * (p : ℝ)) := by
    apply Real.log_nonneg
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not (Nat.primesLE H) (· ≤ B)]
  -- Part 1: q ≤ B
  have hpart1 : ∑ q ∈ (Nat.primesLE H).filter (· ≤ B),
      ((v q - c₁ q : ℕ) : ℝ) * Real.log (q : ℝ) ≤ (B : ℝ) * Real.log (2 * (p : ℝ)) := by
    have hle_sum : ∑ q ∈ (Nat.primesLE H).filter (· ≤ B),
        ((v q - c₁ q : ℕ) : ℝ) * Real.log (q : ℝ) ≤
        ∑ _q ∈ (Nat.primesLE H).filter (· ≤ B), Real.log (2 * (p : ℝ)) := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      rw [Finset.mem_filter, Nat.mem_primesLE] at hq
      have hqp : Nat.Prime q := hq.1.2
      have hq_pos : 0 < q := hqp.pos
      have hlogq_nonneg : 0 ≤ Real.log (q : ℝ) := hqp.log_pos.le
      have hsub_le : ((v q - c₁ q : ℕ) : ℝ) ≤ (v q : ℝ) := by
        exact_mod_cast Nat.sub_le (v q) (c₁ q)
      have hpow_le : q ^ v q ≤ N := (factorization_andricaBinom_bounds n q).1
      have hpow_le_2p : ((q ^ v q : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by
        exact_mod_cast le_trans hpow_le hN_lt_2p.le
      have hlog_pow : (v q : ℝ) * Real.log (q : ℝ) ≤ Real.log (2 * (p : ℝ)) := by
        have h := Real.log_le_log (by positivity) hpow_le_2p
        push_cast at h
        rwa [Real.log_pow] at h
      calc
        ((v q - c₁ q : ℕ) : ℝ) * Real.log (q : ℝ) ≤ (v q : ℝ) * Real.log (q : ℝ) :=
            mul_le_mul_of_nonneg_right hsub_le hlogq_nonneg
        _ ≤ Real.log (2 * (p : ℝ)) := hlog_pow
    have hcard : ((Nat.primesLE H).filter (· ≤ B)).card ≤ B := by
      have hsub : (Nat.primesLE H).filter (· ≤ B) ⊆ Finset.Icc 1 B := by
        intro q hq
        rw [Finset.mem_filter, Nat.mem_primesLE] at hq
        rw [Finset.mem_Icc]
        exact ⟨hq.1.2.pos, hq.2⟩
      calc
        ((Nat.primesLE H).filter (· ≤ B)).card ≤ (Finset.Icc 1 B).card := Finset.card_le_card hsub
        _ = B := by rw [Nat.card_Icc]; omega
    calc
      ∑ q ∈ (Nat.primesLE H).filter (· ≤ B), ((v q - c₁ q : ℕ) : ℝ) * Real.log (q : ℝ)
          ≤ ∑ _q ∈ (Nat.primesLE H).filter (· ≤ B), Real.log (2 * (p : ℝ)) := hle_sum
      _ = (((Nat.primesLE H).filter (· ≤ B)).card : ℝ) * Real.log (2 * (p : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (B : ℝ) * Real.log (2 * (p : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hlog2p_nonneg
  -- Part 2: B < q ≤ H
  set S₂ := (Nat.primesLE H).filter (fun q ↦ ¬ q ≤ B)
  set S₂' := S₂.filter (fun q ↦ v q - c₁ q ≠ 0)
  have hS₂_prop : ∀ q ∈ S₂, v q - c₁ q ≤ 1 ∧ (v q - c₁ q ≠ 0 → p / q ^ 2 < N / q ^ 2) := by
    intro q hq
    simp only [S₂, Finset.mem_filter, Nat.mem_primesLE] at hq
    have hqp : Nat.Prime q := hq.1.2
    have hB1_le_q : B + 1 ≤ q := by omega
    have hN_lt_q3 : N < q ^ 3 := lt_of_lt_of_le hN_lt_B1_3 (Nat.pow_le_pow_left hB1_le_q 3)
    have hlog_lt : Nat.log q N < 3 := Nat.log_lt_of_lt_pow' (by norm_num) hN_lt_q3
    have hv_eq : v q = ((Finset.Ico 1 3).filter (fun i ↦ q ^ i ≤ H % q ^ i + p % q ^ i)).card := by
      change ((N).choose H).factorization q = _
      rw [hN_eq]
      exact Nat.factorization_choose' hqp (hN_eq ▸ hlog_lt)
    have hc1_eq : c₁ q = if q ≤ H % q + p % q then 1 else 0 := by
      change (N / q) - (p / q) - (H / q) = _
      have hdiv1 : (p + H) / q = p / q + H / q + if q ≤ p % q + H % q then 1 else 0 :=
        Nat.add_div hqp.pos
      rw [hN_eq, hdiv1, add_comm (H % q) (p % q)]
      split_ifs <;> omega
    have hIco : Finset.Ico 1 3 = ({1, 2} : Finset ℕ) := by decide
    rw [hv_eq, hIco] at *
    have hv_card :
        (({1, 2} : Finset ℕ).filter (fun i ↦ q ^ i ≤ H % q ^ i + p % q ^ i)).card =
          (if q ≤ H % q + p % q then 1 else 0) +
            (if q ^ 2 ≤ H % q ^ 2 + p % q ^ 2 then 1 else 0) := by
      by_cases h1 : q ≤ H % q + p % q <;> by_cases h2 : q ^ 2 ≤ H % q ^ 2 + p % q ^ 2 <;>
        simp [Finset.filter_insert, Finset.filter_singleton, h1, h2]
    rw [hv_card, hc1_eq]
    refine ⟨by split_ifs <;> omega, ?_⟩
    intro hne
    have h2 : q ^ 2 ≤ H % q ^ 2 + p % q ^ 2 := by
      by_contra hn2
      simp [hn2] at hne
    have hdiv2 : (p + H) / q ^ 2 = p / q ^ 2 + H / q ^ 2 +
        if q ^ 2 ≤ p % q ^ 2 + H % q ^ 2 then 1 else 0 :=
      Nat.add_div (pow_pos hqp.pos 2)
    rw [hN_eq, hdiv2, add_comm (p % q ^ 2) (H % q ^ 2)]
    simp [h2]
  have hpart2 : ∑ q ∈ S₂, ((v q - c₁ q : ℕ) : ℝ) * Real.log (q : ℝ) ≤
      ((N / (B + 1) ^ 2 : ℕ) : ℝ) * Real.log (2 * (p : ℝ)) := by
    have hsum_eq : ∑ q ∈ S₂, ((v q - c₁ q : ℕ) : ℝ) * Real.log (q : ℝ) =
        ∑ q ∈ S₂', Real.log (q : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not S₂ (fun q ↦ v q - c₁ q ≠ 0)]
      have hzero : ∑ q ∈ S₂.filter (fun q ↦ ¬ v q - c₁ q ≠ 0),
          ((v q - c₁ q : ℕ) : ℝ) * Real.log (q : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        rw [Finset.mem_filter] at hq
        have h0 : v q - c₁ q = 0 := by omega
        simp [h0]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Finset.mem_filter] at hq
      have hle1 : v q - c₁ q ≤ 1 := (hS₂_prop q hq.1).1
      have h1 : v q - c₁ q = 1 := by
        have hne := hq.2
        omega
      simp [h1]
    have hle_sum : ∑ q ∈ S₂', Real.log (q : ℝ) ≤ ∑ _q ∈ S₂', Real.log (2 * (p : ℝ)) := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      simp only [S₂', S₂, Finset.mem_filter, Nat.mem_primesLE] at hq
      have hqp : Nat.Prime q := hq.1.1.2
      have hq_le_2p : (q : ℝ) ≤ 2 * (p : ℝ) := by
        exact_mod_cast (by omega : q ≤ 2 * p)
      exact Real.log_le_log (by exact_mod_cast hqp.pos) hq_le_2p
    have hcard_S2' : S₂'.card ≤ (Finset.Icc 1 (N / (B + 1) ^ 2)).card := by
      refine Finset.card_le_card_of_injOn (fun q ↦ N / q ^ 2) ?_ ?_
      · intro q hq
        rw [Finset.mem_coe, Finset.mem_filter] at hq
        have hlt_div : p / q ^ 2 < N / q ^ 2 := (hS₂_prop q hq.1).2 hq.2
        simp only [S₂, Finset.mem_filter, Nat.mem_primesLE] at hq
        have hB1_le_q : B + 1 ≤ q := by omega
        have hdiv_pos : 1 ≤ N / q ^ 2 :=
          Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hlt_div)
        have hdiv_ub : N / q ^ 2 ≤ N / (B + 1) ^ 2 :=
          Nat.div_le_div_left (Nat.pow_le_pow_left hB1_le_q 2) (by positivity)
        rw [Finset.mem_coe, Finset.mem_Icc]
        exact ⟨hdiv_pos, hdiv_ub⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        dsimp only at heq
        rw [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
        have hlt1 : p / q₁ ^ 2 < N / q₁ ^ 2 := (hS₂_prop q₁ hq₁.1).2 hq₁.2
        have hlt2 : p / q₂ ^ 2 < N / q₂ ^ 2 := (hS₂_prop q₂ hq₂.1).2 hq₂.2
        simp only [S₂, Finset.mem_filter, Nat.mem_primesLE] at hq₁ hq₂
        have hq1_pos : 0 < q₁ := hq₁.1.1.2.pos
        have hq2_pos : 0 < q₂ := hq₂.1.1.2.pos
        set d := N / q₁ ^ 2
        have hd_eq : N / q₂ ^ 2 = d := heq.symm
        have hd_pos : 1 ≤ d := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hlt1)
        rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
        · exfalso
          exact kummer_inj_aux hN_eq hH_eq hd_pos hq1_pos hlt1
            (hd_eq ▸ Nat.div_mul_le_self N (q₂ ^ 2)) hlt
        · rfl
        · exfalso
          exact kummer_inj_aux hN_eq hH_eq hd_pos hq2_pos (hd_eq ▸ hlt2)
            (Nat.div_mul_le_self N (q₁ ^ 2)) hgt
    have hcard_le : S₂'.card ≤ N / (B + 1) ^ 2 := by
      calc
        S₂'.card ≤ (Finset.Icc 1 (N / (B + 1) ^ 2)).card := hcard_S2'
        _ = N / (B + 1) ^ 2 := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    calc
      ∑ q ∈ S₂, ((v q - c₁ q : ℕ) : ℝ) * Real.log (q : ℝ)
          = ∑ q ∈ S₂', Real.log (q : ℝ) := hsum_eq
      _ ≤ ∑ _q ∈ S₂', Real.log (2 * (p : ℝ)) := hle_sum
      _ = (S₂'.card : ℝ) * Real.log (2 * (p : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N / (B + 1) ^ 2 : ℕ) : ℝ) * Real.log (2 * (p : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hlog2p_nonneg
  have hsum_coeff : (B : ℝ) + ((N / (B + 1) ^ 2 : ℕ) : ℝ) ≤ 8 * (p : ℝ) ^ ((1 : ℝ) / 3) :=
    kummer_rpow_bound hp100 (by omega : 0 < H) hN_lt_2p h4p_lt_H2 hH2_le_9p hB_lt hB1_3_gt_H2
  calc
    (∑ q ∈ (Nat.primesLE H).filter (· ≤ B), ((v q - c₁ q : ℕ) : ℝ) * Real.log (q : ℝ)) +
        ∑ q ∈ (Nat.primesLE H).filter (fun q ↦ ¬ q ≤ B),
          ((v q - c₁ q : ℕ) : ℝ) * Real.log (q : ℝ)
        ≤ (B : ℝ) * Real.log (2 * (p : ℝ)) +
            ((N / (B + 1) ^ 2 : ℕ) : ℝ) * Real.log (2 * (p : ℝ)) :=
          add_le_add hpart1 hpart2
    _ = ((B : ℝ) + ((N / (B + 1) ^ 2 : ℕ) : ℝ)) * Real.log (2 * (p : ℝ)) := by ring
    _ ≤ 8 * (p : ℝ) ^ ((1 : ℝ) / 3) * Real.log (2 * (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum_coeff hlog2p_nonneg

/-- **T46.3 (Endgame Gateway 3D — First-Carry + Cofactor Deficit Implies `AndricaAt n`)**:
Combines `andricaAt_iff_carry_add_cofactor_lt_log_andricaBinom` (`T40e`) with
`carry_sub_firstCarry_le_rpow_one_third` (`T46.2`) for `nthPrime n ≥ 100`. -/
theorem andricaAt_of_firstCarry_add_cofactor_deficit {n : ℕ} (hp100 : 100 ≤ nthPrime n)
    (hdef :
      andricaFirstCarrySum n +
        (∑ d ∈ Finset.Icc 2 (counterexampleUpper n / (andricaSpan n + 1)),
          (Chebyshev.theta ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.theta ((max (andricaSpan n) (nthPrime n / d) : ℕ) : ℝ))) +
        8 * (nthPrime n : ℝ) ^ ((1 : ℝ) / 3) * Real.log (2 * (nthPrime n : ℝ)) <
      Real.log (andricaBinom n : ℝ)) :
    AndricaAt n := by
  have hcarry := (carry_sub_firstCarry_le_rpow_one_third hp100).2
  have hlt :
      (∑ q ∈ Nat.primesLE (andricaSpan n),
        ((andricaBinom n).factorization q : ℝ) * Real.log (q : ℝ)) +
      (∑ d ∈ Finset.Icc 2 (counterexampleUpper n / (andricaSpan n + 1)),
        (Chebyshev.theta ((counterexampleUpper n / d : ℕ) : ℝ) -
          Chebyshev.theta ((max (andricaSpan n) (nthPrime n / d) : ℕ) : ℝ))) <
      Real.log (andricaBinom n : ℝ) := by
    linarith
  exact (andricaAt_iff_carry_add_cofactor_lt_log_andricaBinom (by omega : 7 ≤ nthPrime n)).mpr hlt

end Andrica
