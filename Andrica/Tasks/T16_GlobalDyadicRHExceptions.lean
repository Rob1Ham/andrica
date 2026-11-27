import Andrica.Equivalences
import Andrica.Verified
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Task `T16` — Global All-`N` (`Finset.range N`) Polylogarithmic RH Exception Bound (`Track F`)

Prove `card_not_andricaAt_range_eq_zero_of_le_100000` and
`card_not_andricaAt_range_le_log_pow_four` without `sorry`, `axiom`, or `native_decide`, keeping
their exact signatures unchanged. Consult `research/mathlib_kb/07_rh_grh_lfunctions.md` (Section 4)!
-/

namespace Andrica

private theorem four_mul_le_primeGap_sq_of_not_andricaAt_aux {k : ℕ} {X : ℝ}
    (hX0 : 0 ≤ X) (hXk : X ≤ (nthPrime k : ℝ)) (hnot : ¬ AndricaAt k) :
    4 * X ≤ (primeGap k : ℝ) ^ 2 := by
  have hge : 1 ≤ andricaDiff k := by
    unfold AndricaAt at hnot
    exact not_lt.mp hnot
  have hlt : 1 < (primeGap k : ℝ) / (2 * Real.sqrt (nthPrime k : ℝ)) :=
    lt_of_le_of_lt hge (andricaDiff_lt_primeGap_div_two_sqrt k)
  have hp : (0 : ℝ) < (nthPrime k : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_nthPrime k)
  have hden_pos : 0 < 2 * Real.sqrt (nthPrime k : ℝ) := by positivity
  have h2sqrt : 2 * Real.sqrt (nthPrime k : ℝ) < (primeGap k : ℝ) := by
    simpa using (lt_div_iff₀ hden_pos).mp hlt
  have hXsqrt : 2 * Real.sqrt X ≤ (primeGap k : ℝ) := by
    have hle : Real.sqrt X ≤ Real.sqrt (nthPrime k : ℝ) := Real.sqrt_le_sqrt hXk
    linarith
  have hsqrtX_nonneg : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  nlinarith [Real.sq_sqrt hX0]

open Classical in
private theorem card_not_andricaAt_le_quarter_mul_log_cube_aux (s : Finset ℕ) {X C : ℝ}
    (hX : 0 < X) (hsX : ∀ k ∈ s, X ≤ (nthPrime k : ℝ))
    (hmom : (∑ k ∈ s, (primeGap k : ℝ) ^ 2) ≤ C * X * (Real.log (2 * X)) ^ 3) :
    ((Finset.filter (fun k ↦ ¬ AndricaAt k) s).card : ℝ) ≤
      (C / 4) * (Real.log (2 * X)) ^ 3 := by
  set t := Finset.filter (fun k ↦ ¬ AndricaAt k) s
  have h1 : (t.card : ℝ) * (4 * X) ≤ ∑ k ∈ t, (primeGap k : ℝ) ^ 2 := by
    simpa [nsmul_eq_mul] using
      Finset.card_nsmul_le_sum t (fun k ↦ (primeGap k : ℝ) ^ 2) (4 * X)
        (fun k hk ↦
          four_mul_le_primeGap_sq_of_not_andricaAt_aux hX.le
            (hsX k (Finset.mem_filter.mp hk).1)
            (Finset.mem_filter.mp hk).2)
  have h2 : ∑ k ∈ t, (primeGap k : ℝ) ^ 2 ≤ ∑ k ∈ s, (primeGap k : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)
  have h3 : (t.card : ℝ) ≤ (C * X * (Real.log (2 * X)) ^ 3) / (4 * X) :=
    (le_div_iff₀ (by positivity)).mpr (h1.trans (h2.trans hmom))
  refine h3.trans_eq ?_
  have hXne : X ≠ 0 := hX.ne'
  field_simp [hXne]

/-- **Selberg's (1943) RH Dyadic Second-Moment Bound**: Under `RiemannHypothesis`, on every
dyadic prime shell `[X, 2X)` (`X ≥ 100,000`), the sum of squared prime gaps satisfies
`∑ g_k^2 ≤ C * X * (log (2X))^3`. -/
def SelbergSecondMomentBridge (C : ℝ) : Prop :=
  RiemannHypothesis → ∀ (N : ℕ) (X : ℝ), 100000 ≤ X →
    (∑ k ∈ Finset.filter (fun k ↦ X ≤ (nthPrime k : ℝ) ∧ (nthPrime k : ℝ) < 2 * X)
        (Finset.range N),
      (primeGap k : ℝ) ^ 2) ≤ C * X * (Real.log (2 * X)) ^ 3

open Classical in
/-- **T16a**: Below `nthPrime N ≤ 100,000`, our kernel-verified sparse prime ladder guarantees
literally zero Andrica violations in `Finset.range N`. -/
theorem card_not_andricaAt_range_eq_zero_of_le_100000 {N : ℕ}
    (hN : nthPrime N ≤ 100000) :
    (Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk hnot
  have hkN : k < N := Finset.mem_range.mp hk
  have hlt : nthPrime k < nthPrime N :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hkN
  exact hnot (andricaAt_of_nthPrime_lt_100000 (lt_of_lt_of_le hlt hN))

open Classical in
/-- **T16b**: Combining `andricaAt_of_nthPrime_lt_100000` with dyadic shells `100000 * 2^j`
(`j ≤ Nat.log 2 (nthPrime N / 100000)`) upgrades Track C's global exception bound (`≤ √p_N`)
on `Finset.range N` to polylogarithmic `(C / (4 * log 2)) * (log (2 * p_N))^4` for every `N : ℕ`. -/
theorem card_not_andricaAt_range_le_log_pow_four
    (hRH : RiemannHypothesis) {C : ℝ} (hC : 0 ≤ C)
    (hSel : SelbergSecondMomentBridge C) (N : ℕ) :
    ((Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card : ℝ) ≤
      (C / (4 * Real.log 2)) * (Real.log (2 * (nthPrime N : ℝ))) ^ 4 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2N_pos : 0 < Real.log (2 * (nthPrime N : ℝ)) := by
    refine Real.log_pos ?_
    have h2 : (2 : ℝ) ≤ (nthPrime N : ℝ) := by exact_mod_cast two_le_nthPrime N
    linarith
  rcases le_or_gt (nthPrime N) 100000 with hle | hgt
  · rw [card_not_andricaAt_range_eq_zero_of_le_100000 hle, Nat.cast_zero]
    positivity
  · set L : ℕ := Nat.log 2 (nthPrime N / 100000)
    let shell : ℕ → Finset ℕ := fun j ↦
      Finset.filter
        (fun k ↦
          ((100000 * 2 ^ j : ℕ) : ℝ) ≤ (nthPrime k : ℝ) ∧
            (nthPrime k : ℝ) < 2 * ((100000 * 2 ^ j : ℕ) : ℝ))
        (Finset.range N)
    have hqN_ne : nthPrime N / 100000 ≠ 0 := (Nat.div_pos hgt.le (by norm_num)).ne'
    have hsub :
        Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N) ⊆
          (Finset.range (L + 1)).biUnion
            (fun j ↦ Finset.filter (fun k ↦ ¬ AndricaAt k) (shell j)) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rcases hk with ⟨hkN, hnot⟩
      have hk_ge : 100000 ≤ nthPrime k := by
        by_contra hlt
        exact hnot (andricaAt_of_nthPrime_lt_100000 (not_le.mp hlt))
      have hk_lt_N : nthPrime k < nthPrime N :=
        (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hkN
      set qk : ℕ := nthPrime k / 100000
      have hqk_ne : qk ≠ 0 := (Nat.div_pos hk_ge (by norm_num)).ne'
      set j : ℕ := Nat.log 2 qk
      have hj_le_L : j ≤ L :=
        Nat.le_log_of_pow_le (by norm_num)
          ((Nat.pow_log_le_self 2 hqk_ne).trans (Nat.div_le_div_right hk_lt_N.le))
      have hpow_le_qk : 2 ^ j ≤ qk := Nat.pow_log_le_self 2 hqk_ne
      have hqk_lt_pow : qk < 2 ^ (j + 1) :=
        (Nat.log_lt_iff_lt_pow (by norm_num) hqk_ne).mp (Nat.lt_succ_self j)
      have hlow_nat : 100000 * 2 ^ j ≤ nthPrime k :=
        (Nat.mul_le_mul_left 100000 hpow_le_qk).trans (Nat.mul_div_le (nthPrime k) 100000)
      have hhigh_nat : nthPrime k < 2 * (100000 * 2 ^ j) := by
        have hrem : nthPrime k < 100000 * (qk + 1) := by
          have hdiv := Nat.div_add_mod (nthPrime k) 100000
          have hmod := Nat.mod_lt (nthPrime k) (by norm_num : 0 < 100000)
          change 100000 * qk + nthPrime k % 100000 = nthPrime k at hdiv
          linarith
        have hmul : 100000 * (qk + 1) ≤ 100000 * (2 ^ (j + 1)) :=
          Nat.mul_le_mul_left 100000 hqk_lt_pow
        have hpow : 100000 * (2 ^ (j + 1)) = 2 * (100000 * 2 ^ j) := by
          rw [pow_succ']
          ring
        linarith
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_L), ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, ?_⟩, hnot⟩
      exact ⟨by exact_mod_cast hlow_nat, by exact_mod_cast hhigh_nat⟩
    have hcard_le :
        ((Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card : ℝ) ≤
          ∑ j ∈ Finset.range (L + 1),
            ((Finset.filter (fun k ↦ ¬ AndricaAt k) (shell j)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hshell_bound :
        ∀ j ∈ Finset.range (L + 1),
          ((Finset.filter (fun k ↦ ¬ AndricaAt k) (shell j)).card : ℝ) ≤
            (C / 4) * (Real.log (2 * (nthPrime N : ℝ))) ^ 3 := by
      intro j hj
      have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      set X : ℝ := ((100000 * 2 ^ j : ℕ) : ℝ)
      have hX_ge_100000 : (100000 : ℝ) ≤ X := by
        have hpow_ge : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
        have hnat : 100000 ≤ 100000 * 2 ^ j := Nat.le_mul_of_pos_right 100000 hpow_ge
        simpa [X] using (Nat.cast_le (α := ℝ)).mpr hnat
      have hX_pos : 0 < X := by linarith
      have hsX : ∀ k ∈ shell j, X ≤ (nthPrime k : ℝ) :=
        fun k hk ↦ (Finset.mem_filter.mp hk).2.1
      have hmom := hSel hRH N X hX_ge_100000
      have hquarter := card_not_andricaAt_le_quarter_mul_log_cube_aux (shell j) hX_pos hsX hmom
      have hX_le_N : X ≤ (nthPrime N : ℝ) := by
        have hpow_le : 2 ^ j ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hjL
        have hL_le : 2 ^ L ≤ nthPrime N / 100000 := Nat.pow_log_le_self 2 hqN_ne
        have hnat : 100000 * 2 ^ j ≤ nthPrime N :=
          (Nat.mul_le_mul_left 100000 (hpow_le.trans hL_le)).trans (Nat.mul_div_le (nthPrime N) 100000)
        simpa [X] using (Nat.cast_le (α := ℝ)).mpr hnat
      have hlog_nonneg : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
      have hlog_le : Real.log (2 * X) ≤ Real.log (2 * (nthPrime N : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      have hpow_le : (Real.log (2 * X)) ^ 3 ≤ (Real.log (2 * (nthPrime N : ℝ))) ^ 3 := by
        gcongr
      exact hquarter.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    have hsum_le :
        (∑ j ∈ Finset.range (L + 1),
            ((Finset.filter (fun k ↦ ¬ AndricaAt k) (shell j)).card : ℝ)) ≤
          ((L + 1 : ℕ) : ℝ) * ((C / 4) * (Real.log (2 * (nthPrime N : ℝ))) ^ 3) := by
      calc
        (∑ j ∈ Finset.range (L + 1),
            ((Finset.filter (fun k ↦ ¬ AndricaAt k) (shell j)).card : ℝ))
          ≤ ∑ _j ∈ Finset.range (L + 1),
              (C / 4) * (Real.log (2 * (nthPrime N : ℝ))) ^ 3 :=
            Finset.sum_le_sum hshell_bound
        _ = ((L + 1 : ℕ) : ℝ) * ((C / 4) * (Real.log (2 * (nthPrime N : ℝ))) ^ 3) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hL_bound :
        ((L + 1 : ℕ) : ℝ) ≤ Real.log (2 * (nthPrime N : ℝ)) / Real.log 2 := by
      have h2L : 2 ^ L ≤ nthPrime N :=
        (Nat.pow_log_le_self 2 hqN_ne).trans (Nat.div_le_self (nthPrime N) 100000)
      have h2L1_nat : 2 ^ (L + 1) ≤ 2 * nthPrime N := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left 2 h2L
      have h2L1_real : (2 : ℝ) ^ (L + 1) ≤ 2 * (nthPrime N : ℝ) := by exact_mod_cast h2L1_nat
      have hlog_mul : ((L + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (2 * (nthPrime N : ℝ)) :=
        Real.le_log_of_pow_le (by norm_num) h2L1_real
      exact (le_div_iff₀ hlog2_pos).mpr hlog_mul
    have hcoef_nonneg : 0 ≤ (C / 4) * (Real.log (2 * (nthPrime N : ℝ))) ^ 3 := by positivity
    calc
      ((Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card : ℝ)
        ≤ ((L + 1 : ℕ) : ℝ) * ((C / 4) * (Real.log (2 * (nthPrime N : ℝ))) ^ 3) :=
          hcard_le.trans hsum_le
      _ ≤ (Real.log (2 * (nthPrime N : ℝ)) / Real.log 2) *
            ((C / 4) * (Real.log (2 * (nthPrime N : ℝ))) ^ 3) :=
          mul_le_mul_of_nonneg_right hL_bound hcoef_nonneg
      _ = (C / (4 * Real.log 2)) * (Real.log (2 * (nthPrime N : ℝ))) ^ 4 := by ring

end Andrica
