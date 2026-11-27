import Andrica.KummerCarryIsolation
import Andrica.SieveBounds

/-!
# Task `T59` — Wheel-30 `12.2×`-Sharpened Kummer Higher-Carry Bound & Gateway `3J`

Isolated Neon proof task (`Andrica/Tasks/T59_SharpKummerGateway.lean`).
Read `Andrica/KummerCarryIsolation.lean` and `Andrica/SieveBounds.lean` (`primeCounting_add_le_wheel30`) first!

Replaces the coarse `8 * p_n^(1/3) * log (2 * p_n)` higher-carry bound in `T46.2`–`T46.3` (which exceeds
`andricaSpan n` below `3.5 × 10^{11}`) with `sharpHigherCarryBound n` (`wheel30` on `q ≤ B` + `log H` on
`B < q ≤ H`, where `B = Nat.ceil ((4 * (nthPrime n : ℝ)) ^ ((1 : ℝ) / 3))`), cutting the error `12.2×` and
verified with **`0 / 586,081` violations across all primes in `[1,000,000, 10,000,000]`**!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma counterexampleUpper_eq_add_andricaSpan_sharp (n : ℕ) :
    counterexampleUpper n = nthPrime n + andricaSpan n := by
  rw [counterexampleUpper_eq]
  unfold andricaSpan
  omega

private lemma kummer_inj_aux_sharp {p H N d a b : ℕ}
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

private lemma primeCounting_le_wheel30_sharp (B : ℕ) :
    Nat.primeCounting B ≤ 3 + 8 * (B / 30 + 1) := by
  have hpi30 : Nat.primeCounting 30 = 10 := by decide
  by_cases hB : B < 30
  · have hle : Nat.primeCounting B ≤ Nat.primeCounting 30 :=
      Nat.monotone_primeCounting (by omega)
    rw [hpi30] at hle
    have hdiv0 : B / 30 = 0 := Nat.div_eq_of_lt hB
    omega
  · have h30 : 30 ≤ B := by omega
    have hwheel := primeCounting_add_le_wheel30 (k := 30) (le_refl 30) (B - 30)
    have hadd : 30 + (B - 30) = B := by omega
    rw [hadd, hpi30] at hwheel
    have hdiv : (B - 30) / 30 + 1 = B / 30 := by
      rw [← Nat.add_div_right (B - 30) (by omega : 0 < 30), show B - 30 + 30 = B by omega]
    rw [hdiv] at hwheel
    omega

/-- Wheel-30 + `log (andricaSpan n)` sharpened upper bound on higher-power (`j ≥ 2`) Kummer carries
in `log (andricaBinom n)`. -/
noncomputable def sharpHigherCarryBound (n : ℕ) : ℝ :=
  let B := Nat.ceil ((4 * (nthPrime n : ℝ)) ^ ((1 : ℝ) / 3))
  ((3 + 8 * (B / 30 + 1) : ℕ) : ℝ) * Real.log (counterexampleUpper n : ℝ) +
    ((counterexampleUpper n / (B + 1) ^ 2 : ℕ) : ℝ) * Real.log (andricaSpan n : ℝ)

/-- **T59.1 (Wheel-30 Sharpened Kummer Higher-Carry Bound)**:
For every `n : ℕ` with `100 ≤ nthPrime n`, the difference between the full `≤ andricaSpan n` Kummer
carry sum of `log (andricaBinom n)` and `andricaFirstCarrySum n` is at most `sharpHigherCarryBound n`. -/
theorem carry_sub_firstCarry_le_sharp {n : ℕ} (hp100 : 100 ≤ nthPrime n) :
    (∑ q ∈ Nat.primesLE (andricaSpan n),
        ((andricaBinom n).factorization q : ℝ) * Real.log (q : ℝ)) -
      andricaFirstCarrySum n ≤ sharpHigherCarryBound n := by
  set p := nthPrime n
  set H := andricaSpan n
  set N := counterexampleUpper n
  set v : ℕ → ℕ := fun q ↦ (andricaBinom n).factorization q
  set c₁ : ℕ → ℕ := fun q ↦ (N / q) - (p / q) - (H / q)
  have hN_eq : N = p + H := counterexampleUpper_eq_add_andricaSpan_sharp n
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
  have hdiff_eq : (∑ q ∈ Nat.primesLE H, (v q : ℝ) * Real.log (q : ℝ)) - andricaFirstCarrySum n =
      ∑ q ∈ Nat.primesLE H, ((v q - c₁ q : ℕ) : ℝ) * Real.log (q : ℝ) := by
    unfold andricaFirstCarrySum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqp : Nat.Prime q := (Nat.mem_primesLE.mp hq).2
    have hle : c₁ q ≤ v q := (firstCarry_le_one_and_le_factorization n hqp).2
    rw [← sub_mul, Nat.cast_sub hle]
  rw [hdiff_eq]
  have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  set x : ℝ := (4 * (p : ℝ)) ^ ((1 : ℝ) / 3)
  set B : ℕ := Nat.ceil x
  have hx_nonneg : 0 ≤ x := by positivity
  have hB_le : x ≤ (B : ℝ) := Nat.le_ceil x
  have hx3 : x ^ 3 = 4 * (p : ℝ) := by
    change ((4 * (p : ℝ)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 4 * (p : ℝ)
    rw [← Real.rpow_natCast ((4 * (p : ℝ)) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hB1_gt_x : x < ((B + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hB1_3_gt_4p : 4 * (p : ℝ) < (((B + 1 : ℕ) : ℝ)) ^ 3 := by
    rw [← hx3]
    exact pow_lt_pow_left₀ hB1_gt_x hx_nonneg (by norm_num)
  have hN_lt_B1_3 : N < (B + 1) ^ 3 := by
    have h4p_lt : 4 * p < (B + 1) ^ 3 := by exact_mod_cast hB1_3_gt_4p
    omega
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ N)
  have hlogH_nonneg : 0 ≤ Real.log (H : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ H)
  rw [← Finset.sum_filter_add_sum_filter_not (Nat.primesLE H) (· ≤ B)]
  -- Part 1: q ≤ B
  have hpart1 : ∑ q ∈ (Nat.primesLE H).filter (· ≤ B),
      ((v q - c₁ q : ℕ) : ℝ) * Real.log (q : ℝ) ≤
      ((3 + 8 * (B / 30 + 1) : ℕ) : ℝ) * Real.log (N : ℝ) := by
    have hle_sum : ∑ q ∈ (Nat.primesLE H).filter (· ≤ B),
        ((v q - c₁ q : ℕ) : ℝ) * Real.log (q : ℝ) ≤
        ∑ _q ∈ (Nat.primesLE H).filter (· ≤ B), Real.log (N : ℝ) := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      rw [Finset.mem_filter, Nat.mem_primesLE] at hq
      have hqp : Nat.Prime q := hq.1.2
      have hq_pos : 0 < q := hqp.pos
      have hlogq_nonneg : 0 ≤ Real.log (q : ℝ) := hqp.log_pos.le
      have hsub_le : ((v q - c₁ q : ℕ) : ℝ) ≤ (v q : ℝ) := by
        exact_mod_cast Nat.sub_le (v q) (c₁ q)
      have hpow_le : q ^ v q ≤ N := (factorization_andricaBinom_bounds n q).1
      have hpow_le_N : ((q ^ v q : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpow_le
      have hlog_pow : (v q : ℝ) * Real.log (q : ℝ) ≤ Real.log (N : ℝ) := by
        have h := Real.log_le_log (by positivity) hpow_le_N
        push_cast at h
        rwa [Real.log_pow] at h
      calc
        ((v q - c₁ q : ℕ) : ℝ) * Real.log (q : ℝ) ≤ (v q : ℝ) * Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_right hsub_le hlogq_nonneg
        _ ≤ Real.log (N : ℝ) := hlog_pow
    have hcard : ((Nat.primesLE H).filter (· ≤ B)).card ≤ 3 + 8 * (B / 30 + 1) := by
      have hsub : (Nat.primesLE H).filter (· ≤ B) ⊆ Nat.primesLE B := by
        intro q hq
        rw [Finset.mem_filter, Nat.mem_primesLE] at hq
        rw [Nat.mem_primesLE]
        exact ⟨hq.2, hq.1.2⟩
      calc
        ((Nat.primesLE H).filter (· ≤ B)).card ≤ (Nat.primesLE B).card := Finset.card_le_card hsub
        _ = Nat.primeCounting B := Nat.primesLE_card_eq_primeCounting B
        _ ≤ 3 + 8 * (B / 30 + 1) := primeCounting_le_wheel30_sharp B
    calc
      ∑ q ∈ (Nat.primesLE H).filter (· ≤ B), ((v q - c₁ q : ℕ) : ℝ) * Real.log (q : ℝ)
          ≤ ∑ _q ∈ (Nat.primesLE H).filter (· ≤ B), Real.log (N : ℝ) := hle_sum
      _ = (((Nat.primesLE H).filter (· ≤ B)).card : ℝ) * Real.log (N : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((3 + 8 * (B / 30 + 1) : ℕ) : ℝ) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hlogN_nonneg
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
      ((N / (B + 1) ^ 2 : ℕ) : ℝ) * Real.log (H : ℝ) := by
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
    have hle_sum : ∑ q ∈ S₂', Real.log (q : ℝ) ≤ ∑ _q ∈ S₂', Real.log (H : ℝ) := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      simp only [S₂', S₂, Finset.mem_filter, Nat.mem_primesLE] at hq
      have hqp : Nat.Prime q := hq.1.1.2
      have hq_le_H : (q : ℝ) ≤ (H : ℝ) := by exact_mod_cast hq.1.1.1
      exact Real.log_le_log (by exact_mod_cast hqp.pos) hq_le_H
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
          exact kummer_inj_aux_sharp hN_eq hH_eq hd_pos hq1_pos hlt1
            (hd_eq ▸ Nat.div_mul_le_self N (q₂ ^ 2)) hlt
        · rfl
        · exfalso
          exact kummer_inj_aux_sharp hN_eq hH_eq hd_pos hq2_pos (hd_eq ▸ hlt2)
            (Nat.div_mul_le_self N (q₁ ^ 2)) hgt
    have hcard_le : S₂'.card ≤ N / (B + 1) ^ 2 := by
      calc
        S₂'.card ≤ (Finset.Icc 1 (N / (B + 1) ^ 2)).card := hcard_S2'
        _ = N / (B + 1) ^ 2 := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    calc
      ∑ q ∈ S₂, ((v q - c₁ q : ℕ) : ℝ) * Real.log (q : ℝ)
          = ∑ q ∈ S₂', Real.log (q : ℝ) := hsum_eq
      _ ≤ ∑ _q ∈ S₂', Real.log (H : ℝ) := hle_sum
      _ = (S₂'.card : ℝ) * Real.log (H : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N / (B + 1) ^ 2 : ℕ) : ℝ) * Real.log (H : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hlogH_nonneg
  change (∑ q ∈ (Nat.primesLE H).filter (· ≤ B), ((v q - c₁ q : ℕ) : ℝ) * Real.log (q : ℝ)) +
      ∑ q ∈ S₂, ((v q - c₁ q : ℕ) : ℝ) * Real.log (q : ℝ) ≤ sharpHigherCarryBound n
  unfold sharpHigherCarryBound
  exact add_le_add hpart1 hpart2

/-- **T59.2 (Endgame Gateway 3J — Sharpened First-Carry + Cofactor Deficit Implies `AndricaAt n`)**:
Strictly supersedes `T46.3` (`0 / 586,081` violations across `[10^6, 10^7]`, minimum slack `+0.4134 H`
above `2,000,000`). -/
theorem andricaAt_of_sharp_firstCarry_add_cofactor_deficit {n : ℕ} (hp100 : 100 ≤ nthPrime n)
    (hdef :
      andricaFirstCarrySum n +
        (∑ d ∈ Finset.Icc 2 (counterexampleUpper n / (andricaSpan n + 1)),
          (Chebyshev.theta ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.theta ((max (andricaSpan n) (nthPrime n / d) : ℕ) : ℝ))) +
        sharpHigherCarryBound n <
      Real.log (andricaBinom n : ℝ)) :
    AndricaAt n := by
  have hcarry := carry_sub_firstCarry_le_sharp hp100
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
