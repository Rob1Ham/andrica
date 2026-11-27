import Andrica.ModularBridgeDischarge

/-!
# Task `T54` — Modular Single-Scale `O_q((log 2X)²)` Shell & Global `O_q((log 2p_N(q,a))³)` Sparsity in APs

Isolated Neon proof task (`Andrica/Tasks/T54_ModularCubicSparsity.lean`).
Read `research/mathlib_kb/17_wave14_cubic_sparsity_maxsmoothdiv_2m.md`,
`Andrica/ModularBridgeDischarge.lean`, and `Andrica/PrimesInAP.lean` first!

Upgrades our Wave 12 modular counterexample sparsity (`T48.7`) from `O_q(log⁴ p_N(q,a))` to
**`O_q((log (2 * p_N(q,a)))^3)`** in every coprime arithmetic progression `p ≡ a [MOD q]`!
By evaluating the modular orthogonality $L^2$ second-difference moment at the single fixed scale
`η = 1 / (4 * Real.sqrt X)` on `X ≥ max ((2 : ℝ) ^ (56 : ℕ)) ((16384 * (Nat.totient q : ℝ)) ^ 4)`
over pairwise disjoint progression-prime-free subintervals
`I_k = [p_k(q,a) + 1, p_k(q,a) + (1 / 2) * Real.sqrt X] ⊆ [X, 3 * X]`, we bypass the `O(log X)` dyadic
gap-shell summation (and don't even need `eventually_exists_prime_modEq_mem_Ioc` for `X ≥ X_cut`!) to prove:
1. `exists_card_not_andricaModEqAt_shell_le_log_sq_of_solvedGRH`: `O_q((log (2 * X))^2)` modular
   counterexamples per dyadic shell `X ≤ p_k(q,a) < 2 * X` (`X ≥ 2`), and
2. `exists_card_not_andricaModEqAt_range_le_log_cube_of_solvedGRH`: **zero-bridge global all-`N`
   `O_q((log (2 * p_N(q,a)))^3)` modular counterexample sparsity**!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

set_option linter.concreteInstances false

/-! ### Private Modular Orthogonality & Fixed-Scale `L²` Moment Helpers -/

private noncomputable def psiModEq (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
    ArithmeticFunction.vonMangoldt n

private noncomputable def psiOneModEq (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
    ArithmeticFunction.vonMangoldt n * (x - (n : ℝ))

private noncomputable def psiOneNonCoprime (q : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ ¬ n.Coprime q),
    ArithmeticFunction.vonMangoldt n * (x - (n : ℝ))

private noncomputable def psiOneCharSum (q : ℕ) (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ((x : ℂ) - (n : ℂ))

private noncomputable def symDiff2 (f : ℝ → ℝ) (u η : ℝ) : ℝ :=
  f (u * (1 + η) ^ 2) - (2 + η) * f (u * (1 + η)) + (1 + η) * f u

private noncomputable def symDiff2C (f : ℝ → ℂ) (u η : ℝ) : ℂ :=
  f (u * (1 + η) ^ 2) - ((2 + η : ℝ) : ℂ) * f (u * (1 + η)) + ((1 + η : ℝ) : ℂ) * f u

private noncomputable def symSecondDiffPsiOneModEqErr (q a : ℕ) (u η : ℝ) : ℝ :=
  (Nat.totient q : ℝ) * symDiff2 (psiOneModEq q a) u η -
    (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η)

private lemma icc_one_eq_ioc_zero (m : ℕ) : Finset.Icc 1 m = Finset.Ioc 0 m := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega

open Classical in
private lemma totient_mul_psiOneModEq_eq {q a : ℕ} [NeZero q] (ha : a.Coprime q) (y : ℝ) :
    ((Nat.totient q : ℝ) : ℂ) * (psiOneModEq q a y : ℂ) =
      ((psiOne y - psiOneNonCoprime q y : ℝ) : ℂ) +
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          χ (a : ZMod q)⁻¹ * psiOneCharSum q χ y := by
  have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hLHS :
      ((Nat.totient q : ℝ) : ℂ) * (psiOneModEq q a y : ℂ) =
        ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
          (if n ≡ a [MOD q] then (Nat.totient q : ℂ) else 0) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) * ((y : ℂ) - (n : ℂ))) := by
    unfold psiOneModEq
    push_cast
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> ring
  have hOrth : ∀ n : ℕ,
      (if n ≡ a [MOD q] then (Nat.totient q : ℂ) else 0) =
        ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * χ (n : ZMod q) := by
    intro n
    have h := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ha_unit (n : ZMod q)
    rw [h]
    congr 1
    rw [eq_comm, ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm]
  have hSum :
      ((Nat.totient q : ℝ) : ℂ) * (psiOneModEq q a y : ℂ) =
        ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * psiOneCharSum q χ y := by
    rw [hLHS]
    calc
      ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
          (if n ≡ a [MOD q] then (Nat.totient q : ℂ) else 0) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) * ((y : ℂ) - (n : ℂ)))
        = ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
            (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * χ (n : ZMod q)) *
              ((ArithmeticFunction.vonMangoldt n : ℂ) * ((y : ℂ) - (n : ℂ))) := by
            refine Finset.sum_congr rfl fun n _ ↦ by rw [hOrth n]
      _ = ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
            ∑ χ : DirichletCharacter ℂ q,
              χ (a : ZMod q)⁻¹ *
                (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) * ((y : ℂ) - (n : ℂ))) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun χ _ ↦ by ring
      _ = ∑ χ : DirichletCharacter ℂ q,
            ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
              χ (a : ZMod q)⁻¹ *
                (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) * ((y : ℂ) - (n : ℂ))) :=
            Finset.sum_comm
      _ = ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * psiOneCharSum q χ y := by
            refine Finset.sum_congr rfl fun χ _ ↦ ?_
            unfold psiOneCharSum
            rw [icc_one_eq_ioc_zero, Finset.mul_sum]
  rw [hSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q))]
  congr 1
  have ha_inv_unit : IsUnit ((a : ZMod q)⁻¹) :=
    ⟨⟨(a : ZMod q)⁻¹, (a : ZMod q),
      (ZMod.inv_mul_eq_one_of_isUnit ha_unit (a : ZMod q)).mpr rfl,
      by rw [mul_comm]; exact (ZMod.inv_mul_eq_one_of_isUnit ha_unit (a : ZMod q)).mpr rfl⟩, rfl⟩
  have h1_inv : (1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ = 1 :=
    MulChar.one_apply ha_inv_unit
  have h1_char : ∀ n : ℕ,
      (1 : DirichletCharacter ℂ q) (n : ZMod q) = if n.Coprime q then (1 : ℂ) else 0 := by
    intro n
    split_ifs with hn
    · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hn)
    · exact MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n q).mp hn)
  have h1_sum :
      psiOneCharSum q 1 y =
        ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n ↦ n.Coprime q),
          (ArithmeticFunction.vonMangoldt n : ℂ) * ((y : ℂ) - (n : ℂ)) := by
    unfold psiOneCharSum
    rw [icc_one_eq_ioc_zero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [h1_char n]
    split_ifs <;> ring
  have hsplit :
      psiOne y =
        (∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n ↦ n.Coprime q),
          ArithmeticFunction.vonMangoldt n * (y - (n : ℝ))) +
        psiOneNonCoprime q y := by
    unfold psiOne psiOneNonCoprime
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊y⌋₊) (fun n ↦ n.Coprime q)
      (fun n ↦ ArithmeticFunction.vonMangoldt n * (y - (n : ℝ)))).symm
  rw [h1_inv, one_mul, h1_sum]
  have hsplitC :
      (psiOne y : ℂ) =
        (∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n ↦ n.Coprime q),
          (ArithmeticFunction.vonMangoldt n : ℂ) * ((y : ℂ) - (n : ℂ))) +
        (psiOneNonCoprime q y : ℂ) := by
    have h := congr_arg (fun r : ℝ ↦ (r : ℂ)) hsplit
    push_cast at h
    exact h
  rw [Complex.ofReal_sub, hsplitC]
  ring

private lemma sum_filter_eq_sum_max {P : ℕ → Prop} [DecidablePred P] (f : ℕ → ℝ)
    {y B : ℝ} (hyB : y ≤ B) :
    ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter P, f n * (y - (n : ℝ)) =
      ∑ n ∈ (Finset.Ioc 0 ⌊B⌋₊).filter P, f n * max (y - (n : ℝ)) 0 := by
  by_cases hy : y < 0
  · rw [Nat.floor_of_nonpos hy.le, Finset.Ioc_eq_empty_of_le (Nat.zero_le 0),
      Finset.filter_empty, Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    rw [max_eq_right (by linarith), mul_zero]
  · push Not at hy
    have hsub : (Finset.Ioc 0 ⌊y⌋₊).filter P ⊆ (Finset.Ioc 0 ⌊B⌋₊).filter P :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hyB))
    have hsum1 :
        ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter P, f n * (y - (n : ℝ)) =
          ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter P, f n * max (y - (n : ℝ)) 0 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_le : (n : ℝ) ≤ y :=
        (Nat.le_floor_iff hy).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
      rw [max_eq_left (sub_nonneg.mpr hn_le)]
    rw [hsum1]
    refine Finset.sum_subset hsub fun n hn hn_not ↦ ?_
    have hn_mem := Finset.mem_filter.mp hn
    have hn_pos := (Finset.mem_Ioc.mp hn_mem.1).1
    have hn_gt : ⌊y⌋₊ < n := by
      by_contra hle
      exact hn_not (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hn_pos, Nat.le_of_not_lt hle⟩, hn_mem.2⟩)
    have hlt : y < (n : ℝ) := by
      have h1 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      have h2 : (⌊y⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_gt
      linarith
    rw [max_eq_right (sub_nonpos.mpr hlt.le), mul_zero]

private lemma psiOneCharSum_eq_sum_max {q : ℕ} (χ : DirichletCharacter ℂ q)
    {y B : ℝ} (hyB : y ≤ B) :
    psiOneCharSum q χ y =
      ∑ n ∈ Finset.Ioc 0 ⌊B⌋₊,
        χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ((max (y - (n : ℝ)) 0 : ℝ) : ℂ) := by
  unfold psiOneCharSum
  rw [icc_one_eq_ioc_zero]
  by_cases hy : y < 0
  · rw [Nat.floor_of_nonpos hy.le, Finset.Ioc_eq_empty_of_le (Nat.zero_le 0), Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
    rw [max_eq_right (by linarith), Complex.ofReal_zero, mul_zero]
  · push Not at hy
    have hsub : Finset.Ioc 0 ⌊y⌋₊ ⊆ Finset.Ioc 0 ⌊B⌋₊ :=
      Finset.Ioc_subset_Ioc_right (Nat.floor_mono hyB)
    have hsum1 :
        ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ((y : ℂ) - (n : ℂ)) =
          ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
            χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ((max (y - (n : ℝ)) 0 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_le : (n : ℝ) ≤ y := (Nat.le_floor_iff hy).mp (Finset.mem_Ioc.mp hn).2
      rw [max_eq_left (sub_nonneg.mpr hn_le)]
      push_cast
      rfl
    rw [hsum1]
    refine Finset.sum_subset hsub fun n hn hn_not ↦ ?_
    have hn_pos := (Finset.mem_Ioc.mp hn).1
    have hn_gt : ⌊y⌋₊ < n := by
      by_contra hle
      exact hn_not (Finset.mem_Ioc.mpr ⟨hn_pos, Nat.le_of_not_lt hle⟩)
    have hlt : y < (n : ℝ) := by
      have h1 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      have h2 : (⌊y⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_gt
      linarith
    rw [max_eq_right (sub_nonpos.mpr hlt.le), Complex.ofReal_zero, mul_zero]

private lemma vonMangoldt_noncoprime_dvd_bound {q n : ℕ} [NeZero q]
    (hnc : ¬ n.Coprime q) (hvm : ArithmeticFunction.vonMangoldt n ≠ 0) :
    ∃ r k : ℕ, r.Prime ∧ r ∣ q ∧ r ∈ Finset.Icc 2 q ∧ 0 < k ∧ r ^ k = n ∧
      ArithmeticFunction.vonMangoldt n ≤ Real.log (q : ℝ) := by
  have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hvm
  rcases hpp with ⟨r, k, hr_nat_prime, hk_pos, hrk⟩
  have hr : r.Prime := Nat.prime_iff.mpr hr_nat_prime
  have hrc : ¬ r.Coprime q := by
    intro hcop
    apply hnc
    rw [← hrk]
    exact hcop.pow_left k
  have hdvd : r ∣ q := (hr.coprime_iff_not_dvd).not_left.mp hrc
  have hle : r ≤ q := Nat.le_of_dvd (NeZero.pos q) hdvd
  have hvm_eq : ArithmeticFunction.vonMangoldt n = Real.log (r : ℝ) := by
    rw [← hrk, ArithmeticFunction.vonMangoldt_apply_pow hk_pos.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hr]
  have hlog_le : Real.log (r : ℝ) ≤ Real.log (q : ℝ) := by
    refine Real.log_le_log ?_ ?_
    · exact_mod_cast hr.pos
    · exact_mod_cast hle
  exact ⟨r, k, hr, hdvd, Finset.mem_Icc.mpr ⟨hr.two_le, hle⟩, hk_pos, hrk, hvm_eq.le.trans hlog_le⟩

private lemma symDiff2_ramp_bounds (n : ℕ) {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) :
    0 ≤ symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η ∧
      symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η ≤ (1 + η) * η * u := by
  unfold symDiff2
  dsimp
  have h1 : u ≤ u * (1 + η) := le_mul_of_one_le_right hu (by linarith)
  have h2 : u * (1 + η) ≤ u * (1 + η) ^ 2 := by
    have : 1 + η ≤ (1 + η) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this hu
  rcases le_or_gt (n : ℝ) u with hnu | hun
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    have heq :
        (u * (1 + η) ^ 2 - (n : ℝ)) - (2 + η) * (u * (1 + η) - (n : ℝ)) + (1 + η) * (u - (n : ℝ)) = 0 := by
      ring
    rw [heq]
    exact ⟨le_rfl, by positivity⟩
  · rcases le_or_gt (n : ℝ) (u * (1 + η)) with hnu1 | hu1n
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
      have heq :
          (u * (1 + η) ^ 2 - (n : ℝ)) - (2 + η) * (u * (1 + η) - (n : ℝ)) + (1 + η) * 0 =
            (1 + η) * ((n : ℝ) - u) := by
        ring
      rw [heq]
      constructor
      · exact mul_nonneg (by linarith) (by linarith)
      · have hle : (n : ℝ) - u ≤ η * u := by linarith
        calc (1 + η) * ((n : ℝ) - u) ≤ (1 + η) * (η * u) :=
              mul_le_mul_of_nonneg_left hle (by linarith)
          _ = (1 + η) * η * u := by ring
    · rcases le_or_gt (n : ℝ) (u * (1 + η) ^ 2) with hnu2 | hu2n
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
        have heq :
            (u * (1 + η) ^ 2 - (n : ℝ)) - (2 + η) * 0 + (1 + η) * 0 =
              u * (1 + η) ^ 2 - (n : ℝ) := by
          ring
        rw [heq]
        constructor
        · linarith
        · have hdiff : u * (1 + η) ^ 2 - u * (1 + η) = (1 + η) * η * u := by ring
          linarith
      · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
        simp only [mul_zero, sub_zero, add_zero]
        exact ⟨le_rfl, by positivity⟩

private lemma symDiff2_ramp_eq_zero_of_le (n : ℕ) {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hn : (n : ℝ) ≤ u) :
    symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η = 0 := by
  unfold symDiff2
  dsimp
  have h1 : u ≤ u * (1 + η) := le_mul_of_one_le_right hu (by linarith)
  have h2 : u * (1 + η) ≤ u * (1 + η) ^ 2 := by
    have : 1 + η ≤ (1 + η) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this hu
  rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

private lemma symDiff2_psiOneModEq_le_mul_psiModEq_sub {q a : ℕ} {u η : ℝ}
    (hu : 0 ≤ u) (hη : 0 ≤ η) :
    symDiff2 (psiOneModEq q a) u η ≤
      (1 + η) * η * u * (psiModEq q a (u * (1 + η) ^ 2) - psiModEq q a u) := by
  set b : ℝ := u * (1 + η) ^ 2
  have hub : u ≤ b := le_mul_of_one_le_right hu (by nlinarith)
  have hu1b : u * (1 + η) ≤ b := by
    dsimp [b]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hu
  have hu_fl : ⌊u⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hub
  have hsub :
      (Finset.Ioc 0 ⌊u⌋₊).filter (fun n ↦ n ≡ a [MOD q]) ⊆
        (Finset.Ioc 0 ⌊b⌋₊).filter (fun n ↦ n ≡ a [MOD q]) :=
    Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hu_fl)
  have hsdiff_eq :
      (Finset.Ioc 0 ⌊b⌋₊).filter (fun n ↦ n ≡ a [MOD q]) \
          (Finset.Ioc 0 ⌊u⌋₊).filter (fun n ↦ n ≡ a [MOD q]) =
        (Finset.Ioc ⌊u⌋₊ ⌊b⌋₊).filter (fun n ↦ n ≡ a [MOD q]) := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hn0, hnb⟩, hmod⟩, hnot⟩
      refine ⟨⟨?_, hnb⟩, hmod⟩
      by_contra hle
      exact hnot ⟨⟨hn0, Nat.le_of_not_lt hle⟩, hmod⟩
    · rintro ⟨⟨hnu, hnb⟩, hmod⟩
      refine ⟨⟨⟨lt_of_le_of_lt (Nat.zero_le _) hnu, hnb⟩, hmod⟩, ?_⟩
      rintro ⟨⟨_, hle⟩, _⟩
      omega
  have hdiff_psi :
      psiModEq q a b - psiModEq q a u =
        ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊b⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
          ArithmeticFunction.vonMangoldt n := by
    unfold psiModEq
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, hsdiff_eq]
  have hdiff2_eq :
      symDiff2 (psiOneModEq q a) u η =
        ∑ n ∈ (Finset.Ioc 0 ⌊b⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
          ArithmeticFunction.vonMangoldt n * symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η := by
    unfold symDiff2 psiOneModEq
    rw [sum_filter_eq_sum_max _ le_rfl, sum_filter_eq_sum_max _ hu1b,
      sum_filter_eq_sum_max _ hub]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hdiff2_eq, hdiff_psi, Finset.mul_sum, ← Finset.sum_sdiff hsub]
  have hlow_zero :
      ∑ n ∈ (Finset.Ioc 0 ⌊u⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
          ArithmeticFunction.vonMangoldt n * symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_le : (n : ℝ) ≤ u :=
      (Nat.le_floor_iff hu).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
    rw [symDiff2_ramp_eq_zero_of_le n hu hη hn_le, mul_zero]
  rw [hlow_zero, add_zero, hsdiff_eq]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hle := (symDiff2_ramp_bounds (u := u) (η := η) n hu hη).2
  calc ArithmeticFunction.vonMangoldt n * symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η
      ≤ ArithmeticFunction.vonMangoldt n * ((1 + η) * η * u) :=
        mul_le_mul_of_nonneg_left hle ArithmeticFunction.vonMangoldt_nonneg
    _ = (1 + η) * η * u * ArithmeticFunction.vonMangoldt n := mul_comm _ _

open Classical in
private lemma abs_symDiff2_psiOneNonCoprime_le {q : ℕ} [NeZero q] {X u η : ℝ}
    (hX : 100000 ≤ X) (hu1 : X ≤ u) (hu2 : u ≤ 3 * X) (hη0 : 0 < η) (hη : η ≤ 1 / 2) :
    |symDiff2 (psiOneNonCoprime q) u η| ≤
      (12 * (q : ℝ) * Real.log (q : ℝ)) * η * X := by
  set b : ℝ := u * (1 + η) ^ 2
  have hX_pos : 0 < X := by linarith
  have hu_pos : 0 < u := by linarith
  have hub : u ≤ b := le_mul_of_one_le_right hu_pos.le (by nlinarith)
  have hu1b : u * (1 + η) ≤ b := by dsimp [b]; exact mul_le_mul_of_nonneg_left (by nlinarith) hu_pos.le
  have hb_le_4u : b ≤ 4 * u := by
    dsimp [b]
    have : (1 + η) ^ 2 ≤ 4 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left this hu_pos.le
    linarith
  have hdiff2_eq :
      symDiff2 (psiOneNonCoprime q) u η =
        ∑ n ∈ (Finset.Ioc 0 ⌊b⌋₊).filter (fun n ↦ ¬ n.Coprime q),
          ArithmeticFunction.vonMangoldt n * symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η := by
    unfold symDiff2 psiOneNonCoprime
    rw [sum_filter_eq_sum_max _ le_rfl, sum_filter_eq_sum_max _ hu1b,
      sum_filter_eq_sum_max _ hub]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have hdiff2_nn : 0 ≤ symDiff2 (psiOneNonCoprime q) u η := by
    rw [hdiff2_eq]
    exact Finset.sum_nonneg fun n _ ↦
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (symDiff2_ramp_bounds (u := u) (η := η) n hu_pos.le hη0.le).1
  rw [abs_of_nonneg hdiff2_nn, hdiff2_eq]
  have hsub_fl :
      (Finset.Ioc 0 ⌊u⌋₊).filter (fun n ↦ ¬ n.Coprime q) ⊆
        (Finset.Ioc 0 ⌊b⌋₊).filter (fun n ↦ ¬ n.Coprime q) :=
    Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hub))
  rw [← Finset.sum_sdiff hsub_fl]
  have hlow_zero :
      ∑ n ∈ (Finset.Ioc 0 ⌊u⌋₊).filter (fun n ↦ ¬ n.Coprime q),
          ArithmeticFunction.vonMangoldt n * symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_le : (n : ℝ) ≤ u :=
      (Nat.le_floor_iff hu_pos.le).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
    rw [symDiff2_ramp_eq_zero_of_le n hu_pos.le hη0.le hn_le, mul_zero]
  rw [hlow_zero, add_zero]
  have hsdiff_eq :
      (Finset.Ioc 0 ⌊b⌋₊).filter (fun n ↦ ¬ n.Coprime q) \
          (Finset.Ioc 0 ⌊u⌋₊).filter (fun n ↦ ¬ n.Coprime q) =
        (Finset.Ioc ⌊u⌋₊ ⌊b⌋₊).filter (fun n ↦ ¬ n.Coprime q) := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hn0, hnb⟩, hnc⟩, hnot⟩
      refine ⟨⟨?_, hnb⟩, hnc⟩
      by_contra hle
      exact hnot ⟨⟨hn0, Nat.le_of_not_lt hle⟩, hnc⟩
    · rintro ⟨⟨hnu, hnb⟩, hnc⟩
      refine ⟨⟨⟨lt_of_le_of_lt (Nat.zero_le _) hnu, hnb⟩, hnc⟩, ?_⟩
      rintro ⟨⟨_, hle⟩, _⟩
      omega
  rw [hsdiff_eq]
  let S : Finset ℕ := (Finset.Ioc ⌊u⌋₊ ⌊b⌋₊).filter
    (fun n ↦ ¬ n.Coprime q ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  have hS_sub0 : S ⊆ (Finset.Ioc ⌊u⌋₊ ⌊b⌋₊).filter (fun n ↦ ¬ n.Coprime q) := by
    intro n hn
    have hm := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1⟩
  have hsum_S :
      ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊b⌋₊).filter (fun n ↦ ¬ n.Coprime q),
          ArithmeticFunction.vonMangoldt n * symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η =
        ∑ n ∈ S,
          ArithmeticFunction.vonMangoldt n * symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η := by
    symm
    refine Finset.sum_subset hS_sub0 fun n hn hnot ↦ ?_
    have hn_mem := Finset.mem_filter.mp hn
    have hvm0 : ArithmeticFunction.vonMangoldt n = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hn_mem.1, hn_mem.2, hne⟩)
    rw [hvm0, zero_mul]
  rw [hsum_S]
  let Sr : ℕ → Finset ℕ := fun r ↦
    (Finset.Ioc ⌊u⌋₊ ⌊4 * u⌋₊).filter (fun n ↦ ∃ k : ℕ, 0 < k ∧ r ^ k = n)
  have hS_sub_union : S ⊆ (Finset.Icc 2 q).biUnion Sr := by
    intro n hn
    have hn_mem := Finset.mem_filter.mp hn
    have hn_ioc := Finset.mem_Ioc.mp hn_mem.1
    obtain ⟨r, k, _, _, hr_icc, hk_pos, hrk, _⟩ :=
      vonMangoldt_noncoprime_dvd_bound hn_mem.2.1 hn_mem.2.2
    refine Finset.mem_biUnion.mpr ⟨r, hr_icc, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨hn_ioc.1, hn_ioc.2.trans (Nat.floor_mono hb_le_4u)⟩, k, hk_pos, hrk⟩
  have hSr_card : ∀ r ∈ Finset.Icc 2 q, (Sr r).card ≤ 2 := by
    intro r hr
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    by_cases hne : (Sr r).Nonempty
    · set n₀ : ℕ := (Sr r).min' hne
      have hn₀_mem : n₀ ∈ Sr r := Finset.min'_mem _ hne
      have hn₀_filt := Finset.mem_filter.mp hn₀_mem
      have hn₀_ioc := Finset.mem_Ioc.mp hn₀_filt.1
      obtain ⟨k₀, hk₀_pos, hrk₀⟩ := hn₀_filt.2
      have hu_lt_n₀ : u < (n₀ : ℝ) := by
        have h1 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
        have h2 : (⌊u⌋₊ : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast hn₀_ioc.1
        linarith
      have hSr_sub2 : Sr r ⊆ ({r ^ k₀, r ^ (k₀ + 1)} : Finset ℕ) := by
        intro n hn
        have hn_filt := Finset.mem_filter.mp hn
        have hn_ioc := Finset.mem_Ioc.mp hn_filt.1
        obtain ⟨k, _, hrk⟩ := hn_filt.2
        have hn₀_le_n : n₀ ≤ n := Finset.min'_le _ n hn
        have hk₀_le_k : k₀ ≤ k := by
          by_contra hlt
          have hlt' : k < k₀ := Nat.lt_of_not_le hlt
          have hpow_lt : r ^ k < r ^ k₀ := Nat.pow_lt_pow_right (by omega) hlt'
          omega
        have hk_lt : k < k₀ + 2 := by
          by_contra hge
          have hge' : k₀ + 2 ≤ k := Nat.le_of_not_lt hge
          have h4n₀ : 4 * n₀ ≤ n := by
            calc 4 * n₀ = 2 ^ 2 * r ^ k₀ := by rw [hrk₀]
              _ ≤ r ^ 2 * r ^ k₀ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr2 2)
              _ = r ^ (k₀ + 2) := by rw [← pow_add]; ring_nf
              _ ≤ r ^ k := Nat.pow_le_pow_right (by omega) hge'
              _ = n := hrk
          have hn_le_4u : (n : ℝ) ≤ 4 * u :=
            (Nat.cast_le.mpr hn_ioc.2).trans (Nat.floor_le (by positivity))
          have h4n₀_real : 4 * (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4n₀
          linarith
        have hcases : k = k₀ ∨ k = k₀ + 1 := by omega
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases hcases with hk_eq | hk_eq
        · left; rw [← hrk, hk_eq, hrk₀]
        · right; rw [← hrk, hk_eq]
      exact (Finset.card_le_card hSr_sub2).trans (Finset.card_le_two)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      norm_num
  have hS_card : S.card ≤ 2 * q := by
    calc S.card ≤ ((Finset.Icc 2 q).biUnion Sr).card := Finset.card_le_card hS_sub_union
      _ ≤ ∑ r ∈ Finset.Icc 2 q, (Sr r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Finset.Icc 2 q, 2 := Finset.sum_le_sum hSr_card
      _ = (Finset.Icc 2 q).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * q := by rw [Nat.card_Icc]; omega
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hlog_q_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_ge1
  have hterm_le : ∀ n ∈ S,
      ArithmeticFunction.vonMangoldt n * symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η ≤
        (6 * Real.log (q : ℝ)) * η * X := by
    intro n hn
    have hn_mem := Finset.mem_filter.mp hn
    obtain ⟨_, _, _, _, _, _, _, hvm_le⟩ :=
      vonMangoldt_noncoprime_dvd_bound hn_mem.2.1 hn_mem.2.2
    have hram := (symDiff2_ramp_bounds (u := u) (η := η) n hu_pos.le hη0.le).2
    have hram_le : (1 + η) * η * u ≤ 6 * η * X := by
      have h1 : 1 + η ≤ 2 := by linarith
      have h2 : (1 + η) * η * u ≤ 2 * η * (3 * X) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hη0.le) hu2 hu_pos.le (by positivity)
      linarith
    calc ArithmeticFunction.vonMangoldt n * symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η
        ≤ Real.log (q : ℝ) * ((1 + η) * η * u) :=
          mul_le_mul hvm_le hram
            (symDiff2_ramp_bounds (u := u) (η := η) n hu_pos.le hη0.le).1 hlog_q_nn
      _ ≤ Real.log (q : ℝ) * (6 * η * X) := mul_le_mul_of_nonneg_left hram_le hlog_q_nn
      _ = (6 * Real.log (q : ℝ)) * η * X := by ring
  calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η
      ≤ ∑ _n ∈ S, ((6 * Real.log (q : ℝ)) * η * X) := Finset.sum_le_sum hterm_le
    _ = (S.card : ℝ) * ((6 * Real.log (q : ℝ)) * η * X) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (q : ℝ)) * ((6 * Real.log (q : ℝ)) * η * X) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hS_card
    _ = (12 * (q : ℝ) * Real.log (q : ℝ)) * η * X := by ring

private lemma integrableOn_finset_sum_Icc {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ} (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) (Set.Icc a b)) :
    MeasureTheory.IntegrableOn (fun u ↦ ∑ i ∈ s, f i u) (Set.Icc a b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have h1 : MeasureTheory.IntegrableOn (f i) (Set.Icc a b) :=
        hf i (Finset.mem_insert_self i s)
      have h2 : MeasureTheory.IntegrableOn (fun u ↦ ∑ j ∈ s, f j u) (Set.Icc a b) :=
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have hsum : (fun u ↦ ∑ j ∈ insert i s, f j u) = fun u ↦ f i u + ∑ j ∈ s, f j u := by
        ext u
        exact Finset.sum_insert hi
      rw [hsum]
      exact h1.add h2

private lemma setIntegral_finset_sum_Icc {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ} (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) (Set.Icc a b)) :
    (∫ u : ℝ in Set.Icc a b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u : ℝ in Set.Icc a b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have h1 : MeasureTheory.IntegrableOn (f i) (Set.Icc a b) :=
        hf i (Finset.mem_insert_self i s)
      have h2 : MeasureTheory.IntegrableOn (fun u ↦ ∑ j ∈ s, f j u) (Set.Icc a b) :=
        integrableOn_finset_sum_Icc s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have hsum : (fun u ↦ ∑ j ∈ insert i s, f j u) = fun u ↦ f i u + ∑ j ∈ s, f j u := by
        ext u
        exact Finset.sum_insert hi
      rw [hsum, MeasureTheory.integral_add h1 h2, Finset.sum_insert hi,
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

open Classical in
private lemma exists_symSecondDiffPsiOneModEqErr_L2 {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hCharL2 : DirichletLNonvanishingRightOfHalf →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∃ K : ℝ, 0 < K ∧ ∀ X η : ℝ, 100000 ≤ X → 1 / X ≤ η → η ≤ 1 / 2 →
          (∫ u : ℝ in Set.Icc X (3 * X),
            ‖(∑ n ∈ Finset.Icc 1 ⌊u * (1 + η) ^ 2⌋₊,
                  χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * (((u * (1 + η) ^ 2 : ℝ) : ℂ) - (n : ℂ))) -
                ((2 + η : ℝ) : ℂ) *
                  (∑ n ∈ Finset.Icc 1 ⌊u * (1 + η)⌋₊,
                    χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * (((u * (1 + η) : ℝ) : ℂ) - (n : ℂ))) +
                ((1 + η : ℝ) : ℂ) *
                  (∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
                    χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ((u : ℂ) - (n : ℂ)))‖ ^ 2) ≤
            K * X ^ 4 * η ^ 3 * (Real.log X) ^ 2) :
    ∃ K_mod : ℝ, 0 < K_mod ∧ ∀ X η : ℝ, 100000 ≤ X → 1 / X ≤ η → η ≤ 1 / 2 →
      (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneModEqErr q a u η) ^ 2) ≤
        K_mod * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by
  have : Fact DirichletLNonvanishingRightOfHalf := ⟨hGRH⟩
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := exists_symSecondDiff_sharp_L2_of_rh riemannHypothesis
  let K_fn : DirichletCharacter ℂ q → ℝ := fun χ ↦
    if hχ : χ = 1 then 0 else Classical.choose (hCharL2 hGRH χ hχ)
  have hK_fn_nn : ∀ χ, 0 ≤ K_fn χ := by
    intro χ
    dsimp [K_fn]
    split_ifs with hχ
    · exact le_rfl
    · exact (Classical.choose_spec (hCharL2 hGRH χ hχ)).1.le
  have hK_fn_bound : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      ∀ X η : ℝ, 100000 ≤ X → 1 / X ≤ η → η ≤ 1 / 2 →
        (∫ u : ℝ in Set.Icc X (3 * X), ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2) ≤
          K_fn χ * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by
    intro χ hχ X η hX hη1 hη2
    have hne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
    dsimp [K_fn]
    split_ifs with h1
    · exact absurd h1 hne
    · exact (Classical.choose_spec (hCharL2 hGRH χ h1)).2 X η hX hη1 hη2
  set s : Finset (DirichletCharacter ℂ q) := Finset.univ.erase 1
  set K_chars : ℝ := ∑ χ ∈ s, K_fn χ
  have hK_chars_nn : 0 ≤ K_chars := Finset.sum_nonneg fun χ _ ↦ hK_fn_nn χ
  set K_nc : ℝ := 288 * ((q : ℝ) * Real.log (q : ℝ)) ^ 2
  have hK_nc_nn : 0 ≤ K_nc := by dsimp [K_nc]; positivity
  set K_mod : ℝ := 3 * K₀ + 3 * K_nc + 3 * (s.card : ℝ) * K_chars
  have hK_mod_pos : 0 < K_mod := by dsimp [K_mod]; positivity
  refine ⟨K_mod, hK_mod_pos, fun X η hX hη1 hη2 ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (one_div_pos.mpr hX_pos) hη1
  set B : ℝ := 3 * X * (1 + η) ^ 2
  have hu_le_B : ∀ u ∈ Set.Icc X (3 * X),
      u ≤ B ∧ u * (1 + η) ≤ B ∧ u * (1 + η) ^ 2 ≤ B := by
    intro u hu
    have h1 : (1 : ℝ) ≤ 1 + η := by linarith
    have h2 : 1 + η ≤ (1 + η) ^ 2 := by nlinarith
    refine ⟨?_, ?_, ?_⟩
    · calc u ≤ 3 * X := hu.2
        _ ≤ 3 * X * (1 + η) ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
    · calc u * (1 + η) ≤ (3 * X) * (1 + η) := mul_le_mul_of_nonneg_right hu.2 (by linarith)
        _ ≤ 3 * X * (1 + η) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    · exact mul_le_mul_of_nonneg_right hu.2 (by positivity)
  have hInt_psiOne : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ (symSecondDiffPsiOneErr u η) ^ 2) (Set.Icc X (3 * X)) := by
    let g : ℝ → ℝ := fun y ↦
      ∑ n ∈ Finset.Ioc 0 ⌊B⌋₊, ArithmeticFunction.vonMangoldt n * max (y - (n : ℝ)) 0
    have hg_cont : Continuous g := continuous_finsetSum _ fun n _ ↦
      continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
    let F : ℝ → ℝ := fun u ↦
      ((g (u * (1 + η) ^ 2) - (u * (1 + η) ^ 2 - 1) ^ 2 / 2) -
        (2 + η) * (g (u * (1 + η)) - (u * (1 + η) - 1) ^ 2 / 2) +
        (1 + η) * (g u - (u - 1) ^ 2 / 2)) ^ 2
    have hF_cont : Continuous F := by
      have hc0 : Continuous (fun u : ℝ ↦ g u - (u - 1) ^ 2 / 2) :=
        hg_cont.sub (((continuous_id.sub continuous_const).pow 2).div_const 2)
      have hc1 : Continuous (fun u : ℝ ↦ g (u * (1 + η)) - (u * (1 + η) - 1) ^ 2 / 2) :=
        (hg_cont.comp (continuous_id.mul continuous_const)).sub
          ((((continuous_id.mul continuous_const).sub continuous_const).pow 2).div_const 2)
      have hc2 : Continuous (fun u : ℝ ↦ g (u * (1 + η) ^ 2) - (u * (1 + η) ^ 2 - 1) ^ 2 / 2) :=
        (hg_cont.comp (continuous_id.mul continuous_const)).sub
          ((((continuous_id.mul continuous_const).sub continuous_const).pow 2).div_const 2)
      exact ((hc2.sub (continuous_const.mul hc1)).add (continuous_const.mul hc0)).pow 2
    have hcongr : Set.EqOn (fun u : ℝ ↦ (symSecondDiffPsiOneErr u η) ^ 2) F (Set.Icc X (3 * X)) := by
      intro u hu
      obtain ⟨hu1', hu2', hu3'⟩ := hu_le_B u hu
      dsimp [F]
      unfold symSecondDiffPsiOneErr psiOneCentered psiOne
      have h_eq : ∀ {y : ℝ}, y ≤ B →
          (∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n * (y - (n : ℝ))) = g y := by
        intro y hyB
        have h := sum_filter_eq_sum_max (P := fun _ ↦ True)
          (fun n ↦ ArithmeticFunction.vonMangoldt n) hyB
        simpa [g] using h
      rw [h_eq hu3', h_eq hu2', h_eq hu1']
    exact (hF_cont.continuousOn.congr hcongr).integrableOn_compact isCompact_Icc
  have hInt_nc : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ (symDiff2 (psiOneNonCoprime q) u η) ^ 2) (Set.Icc X (3 * X)) := by
    let g : ℝ → ℝ := fun y ↦
      ∑ n ∈ (Finset.Ioc 0 ⌊B⌋₊).filter (fun n ↦ ¬ n.Coprime q),
        ArithmeticFunction.vonMangoldt n * max (y - (n : ℝ)) 0
    have hg_cont : Continuous g := continuous_finsetSum _ fun n _ ↦
      continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
    let F : ℝ → ℝ := fun u ↦ (symDiff2 g u η) ^ 2
    have hF_cont : Continuous F :=
      (((hg_cont.comp (continuous_id.mul continuous_const)).sub
        (continuous_const.mul (hg_cont.comp (continuous_id.mul continuous_const)))).add
        (continuous_const.mul hg_cont)).pow 2
    have hcongr : Set.EqOn (fun u : ℝ ↦ (symDiff2 (psiOneNonCoprime q) u η) ^ 2) F
        (Set.Icc X (3 * X)) := by
      intro u hu
      obtain ⟨hu1', hu2', hu3'⟩ := hu_le_B u hu
      dsimp [F]
      unfold symDiff2 psiOneNonCoprime
      rw [sum_filter_eq_sum_max _ hu3', sum_filter_eq_sum_max _ hu2', sum_filter_eq_sum_max _ hu1']
    exact (hF_cont.continuousOn.congr hcongr).integrableOn_compact isCompact_Icc
  have hInt_char : ∀ χ : DirichletCharacter ℂ q, MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2) (Set.Icc X (3 * X)) := by
    intro χ
    let g : ℝ → ℂ := fun y ↦
      ∑ n ∈ Finset.Ioc 0 ⌊B⌋₊,
        χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ((max (y - (n : ℝ)) 0 : ℝ) : ℂ)
    have hg_cont : Continuous g := continuous_finsetSum _ fun n _ ↦
      continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_id.sub continuous_const).max continuous_const))
    let F : ℝ → ℝ := fun u ↦ ‖symDiff2C g u η‖ ^ 2
    have hF_cont : Continuous F :=
      ((((hg_cont.comp (continuous_id.mul continuous_const)).sub
        (continuous_const.mul (hg_cont.comp (continuous_id.mul continuous_const)))).add
        (continuous_const.mul hg_cont)).norm).pow 2
    have hcongr : Set.EqOn (fun u : ℝ ↦ ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2) F
        (Set.Icc X (3 * X)) := by
      intro u hu
      obtain ⟨hu1', hu2', hu3'⟩ := hu_le_B u hu
      dsimp [F]
      unfold symDiff2C
      rw [psiOneCharSum_eq_sum_max χ hu3', psiOneCharSum_eq_sum_max χ hu2',
        psiOneCharSum_eq_sum_max χ hu1']
    exact (hF_cont.continuousOn.congr hcongr).integrableOn_compact isCompact_Icc
  have hInt_mod : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ (symSecondDiffPsiOneModEqErr q a u η) ^ 2) (Set.Icc X (3 * X)) := by
    let g : ℝ → ℝ := fun y ↦
      ∑ n ∈ (Finset.Ioc 0 ⌊B⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
        ArithmeticFunction.vonMangoldt n * max (y - (n : ℝ)) 0
    have hg_cont : Continuous g := continuous_finsetSum _ fun n _ ↦
      continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
    let F : ℝ → ℝ := fun u ↦
      ((Nat.totient q : ℝ) * symDiff2 g u η - (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η)) ^ 2
    have hF_cont : Continuous F := by
      have h1 : Continuous (fun u : ℝ ↦ (Nat.totient q : ℝ) * symDiff2 g u η) :=
        continuous_const.mul (((hg_cont.comp (continuous_id.mul continuous_const)).sub
          (continuous_const.mul (hg_cont.comp (continuous_id.mul continuous_const)))).add
          (continuous_const.mul hg_cont))
      have h2 : Continuous (fun u : ℝ ↦ (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η)) :=
        ((((continuous_const.mul (continuous_id.pow 2)).mul continuous_const).mul
          continuous_const).mul continuous_const)
      exact (h1.sub h2).pow 2
    have hcongr : Set.EqOn (fun u : ℝ ↦ (symSecondDiffPsiOneModEqErr q a u η) ^ 2) F
        (Set.Icc X (3 * X)) := by
      intro u hu
      obtain ⟨hu1', hu2', hu3'⟩ := hu_le_B u hu
      dsimp [F]
      unfold symSecondDiffPsiOneModEqErr symDiff2 psiOneModEq
      rw [sum_filter_eq_sum_max _ hu3', sum_filter_eq_sum_max _ hu2', sum_filter_eq_sum_max _ hu1']
    exact (hF_cont.continuousOn.congr hcongr).integrableOn_compact isCompact_Icc
  have hpt_bound : ∀ u : ℝ,
      (symSecondDiffPsiOneModEqErr q a u η) ^ 2 ≤
        3 * (symSecondDiffPsiOneErr u η) ^ 2 +
          3 * (symDiff2 (psiOneNonCoprime q) u η) ^ 2 +
          3 * (s.card : ℝ) * ∑ χ ∈ s, ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2 := by
    intro u
    have hsplit :
        ((symSecondDiffPsiOneModEqErr q a u η : ℝ) : ℂ) =
          (symSecondDiffPsiOneErr u η : ℂ) -
            (symDiff2 (psiOneNonCoprime q) u η : ℂ) +
            ∑ χ ∈ s, χ (a : ZMod q)⁻¹ * symDiff2C (psiOneCharSum q χ) u η := by
      have he0 := totient_mul_psiOneModEq_eq ha u
      have he1 := totient_mul_psiOneModEq_eq ha (u * (1 + η))
      have he2 := totient_mul_psiOneModEq_eq ha (u * (1 + η) ^ 2)
      have hsum_comb :
          (∑ χ ∈ s, χ (a : ZMod q)⁻¹ * psiOneCharSum q χ (u * (1 + η) ^ 2)) -
            ((2 + η : ℝ) : ℂ) * (∑ χ ∈ s, χ (a : ZMod q)⁻¹ * psiOneCharSum q χ (u * (1 + η))) +
            ((1 + η : ℝ) : ℂ) * (∑ χ ∈ s, χ (a : ZMod q)⁻¹ * psiOneCharSum q χ u) =
            ∑ χ ∈ s, χ (a : ZMod q)⁻¹ *
              (psiOneCharSum q χ (u * (1 + η) ^ 2) -
                ((2 + η : ℝ) : ℂ) * psiOneCharSum q χ (u * (1 + η)) +
                ((1 + η : ℝ) : ℂ) * psiOneCharSum q χ u) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun χ _ ↦ by ring
      unfold symSecondDiffPsiOneModEqErr symSecondDiffPsiOneErr psiOneCentered
        symDiff2 symDiff2C
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_div] at he0 he1 he2 hsum_comb ⊢
      rw [← hsum_comb]
      have hmain_id' :
          (((u * (1 + η) ^ 2 : ℂ) - 1) ^ 2 / 2 -
              (2 + (η : ℂ)) * ((u * (1 + η) - 1) ^ 2 / 2) +
              (1 + (η : ℂ)) * ((u - 1) ^ 2 / 2)) =
            1 / 2 * (u : ℂ) ^ 2 * (η : ℂ) ^ 2 * (1 + (η : ℂ)) * (2 + (η : ℂ)) := by
        ring
      linear_combination he2 - (2 + (η : ℂ)) * he1 + (1 + (η : ℂ)) * he0 - hmain_id'
    have hnorm_eq :
        (symSecondDiffPsiOneModEqErr q a u η) ^ 2 =
          ‖((symSecondDiffPsiOneModEqErr q a u η : ℝ) : ℂ)‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm_eq, hsplit]
    set A : ℝ := ‖(symSecondDiffPsiOneErr u η : ℂ)‖
    set B' : ℝ := ‖(symDiff2 (psiOneNonCoprime q) u η : ℂ)‖
    set C' : ℝ := ‖∑ χ ∈ s, χ (a : ZMod q)⁻¹ * symDiff2C (psiOneCharSum q χ) u η‖
    have htri1 :
        ‖(symSecondDiffPsiOneErr u η : ℂ) - (symDiff2 (psiOneNonCoprime q) u η : ℂ) +
            ∑ χ ∈ s, χ (a : ZMod q)⁻¹ * symDiff2C (psiOneCharSum q χ) u η‖ ≤
          ‖(symSecondDiffPsiOneErr u η : ℂ) - (symDiff2 (psiOneNonCoprime q) u η : ℂ)‖ + C' :=
      norm_add_le _ _
    have htri2 :
        ‖(symSecondDiffPsiOneErr u η : ℂ) - (symDiff2 (psiOneNonCoprime q) u η : ℂ)‖ ≤ A + B' :=
      norm_sub_le _ _
    have htri :
        ‖(symSecondDiffPsiOneErr u η : ℂ) - (symDiff2 (psiOneNonCoprime q) u η : ℂ) +
            ∑ χ ∈ s, χ (a : ZMod q)⁻¹ * symDiff2C (psiOneCharSum q χ) u η‖ ≤ A + B' + C' :=
      by linarith
    have hsq3 :
        ‖(symSecondDiffPsiOneErr u η : ℂ) - (symDiff2 (psiOneNonCoprime q) u η : ℂ) +
            ∑ χ ∈ s, χ (a : ZMod q)⁻¹ * symDiff2C (psiOneCharSum q χ) u η‖ ^ 2 ≤
          3 * A ^ 2 + 3 * B' ^ 2 + 3 * C' ^ 2 := by
      have h1 : (A + B' + C') ^ 2 ≤ 3 * A ^ 2 + 3 * B' ^ 2 + 3 * C' ^ 2 := by
        nlinarith [sq_nonneg (A - B'), sq_nonneg (B' - C'), sq_nonneg (C' - A)]
      have h2 :
          ‖(symSecondDiffPsiOneErr u η : ℂ) - (symDiff2 (psiOneNonCoprime q) u η : ℂ) +
              ∑ χ ∈ s, χ (a : ZMod q)⁻¹ * symDiff2C (psiOneCharSum q χ) u η‖ ^ 2 ≤
            (A + B' + C') ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      exact h2.trans h1
    have hA_eq : A ^ 2 = (symSecondDiffPsiOneErr u η) ^ 2 := by
      dsimp [A]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hB_eq : B' ^ 2 = (symDiff2 (psiOneNonCoprime q) u η) ^ 2 := by
      dsimp [B']; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hC_le : C' ^ 2 ≤ (s.card : ℝ) * ∑ χ ∈ s, ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2 := by
      have h1 : C' ≤ ∑ χ ∈ s, ‖symDiff2C (psiOneCharSum q χ) u η‖ := by
        dsimp [C']
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_)
        rw [norm_mul]
        calc ‖χ (a : ZMod q)⁻¹‖ * ‖symDiff2C (psiOneCharSum q χ) u η‖
            ≤ 1 * ‖symDiff2C (psiOneCharSum q χ) u η‖ :=
              mul_le_mul_of_nonneg_right (norm_dirichletCharacter_le_one χ _) (norm_nonneg _)
          _ = ‖symDiff2C (psiOneCharSum q χ) u η‖ := one_mul _
      have h2 : C' ^ 2 ≤ (∑ χ ∈ s, ‖symDiff2C (psiOneCharSum q χ) u η‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact h2.trans (sq_sum_le_card_mul_sum_sq)
    rw [hA_eq, hB_eq] at hsq3
    nlinarith
  have hInt_sum_chars : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ ∑ χ ∈ s, ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2) (Set.Icc X (3 * X)) :=
    integrableOn_finset_sum_Icc s (fun χ u ↦ ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2)
      fun χ _ ↦ hInt_char χ
  have hInt_rhs : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ 3 * (symSecondDiffPsiOneErr u η) ^ 2 +
        3 * (symDiff2 (psiOneNonCoprime q) u η) ^ 2 +
        3 * (s.card : ℝ) * ∑ χ ∈ s, ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2)
      (Set.Icc X (3 * X)) :=
    ((hInt_psiOne.const_mul 3).add (hInt_nc.const_mul 3)).add
      (hInt_sum_chars.const_mul (3 * (s.card : ℝ)))
  have hInt_mono :
      (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneModEqErr q a u η) ^ 2) ≤
        3 * (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2) +
          3 * (∫ u : ℝ in Set.Icc X (3 * X), (symDiff2 (psiOneNonCoprime q) u η) ^ 2) +
          3 * (s.card : ℝ) *
            ∑ χ ∈ s, (∫ u : ℝ in Set.Icc X (3 * X), ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2) := by
    have h1 := MeasureTheory.setIntegral_mono_on hInt_mod hInt_rhs measurableSet_Icc
      fun u _ ↦ hpt_bound u
    have hAB : MeasureTheory.IntegrableOn
        (fun u : ℝ ↦ 3 * (symSecondDiffPsiOneErr u η) ^ 2 +
          3 * (symDiff2 (psiOneNonCoprime q) u η) ^ 2) (Set.Icc X (3 * X)) :=
      (hInt_psiOne.const_mul 3).add (hInt_nc.const_mul 3)
    have h2 :
        (∫ u : ℝ in Set.Icc X (3 * X),
            3 * (symSecondDiffPsiOneErr u η) ^ 2 +
              3 * (symDiff2 (psiOneNonCoprime q) u η) ^ 2 +
              3 * (s.card : ℝ) * ∑ χ ∈ s, ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2) =
          3 * (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2) +
            3 * (∫ u : ℝ in Set.Icc X (3 * X), (symDiff2 (psiOneNonCoprime q) u η) ^ 2) +
            3 * (s.card : ℝ) *
              ∑ χ ∈ s, (∫ u : ℝ in Set.Icc X (3 * X), ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2) := by
      calc (∫ u : ℝ in Set.Icc X (3 * X),
              (3 * (symSecondDiffPsiOneErr u η) ^ 2 +
                3 * (symDiff2 (psiOneNonCoprime q) u η) ^ 2) +
                3 * (s.card : ℝ) * ∑ χ ∈ s, ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2)
          = (∫ u : ℝ in Set.Icc X (3 * X),
                3 * (symSecondDiffPsiOneErr u η) ^ 2 +
                  3 * (symDiff2 (psiOneNonCoprime q) u η) ^ 2) +
              ∫ u : ℝ in Set.Icc X (3 * X),
                3 * (s.card : ℝ) * ∑ χ ∈ s, ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2 :=
            MeasureTheory.integral_add hAB (hInt_sum_chars.const_mul (3 * (s.card : ℝ)))
        _ = ((∫ u : ℝ in Set.Icc X (3 * X), 3 * (symSecondDiffPsiOneErr u η) ^ 2) +
                ∫ u : ℝ in Set.Icc X (3 * X), 3 * (symDiff2 (psiOneNonCoprime q) u η) ^ 2) +
              ∫ u : ℝ in Set.Icc X (3 * X),
                3 * (s.card : ℝ) * ∑ χ ∈ s, ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2 := by
            congr 1
            exact MeasureTheory.integral_add (hInt_psiOne.const_mul 3) (hInt_nc.const_mul 3)
        _ = 3 * (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2) +
              3 * (∫ u : ℝ in Set.Icc X (3 * X), (symDiff2 (psiOneNonCoprime q) u η) ^ 2) +
              3 * (s.card : ℝ) *
                ∑ χ ∈ s, (∫ u : ℝ in Set.Icc X (3 * X), ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2) := by
            rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
              MeasureTheory.integral_const_mul,
              setIntegral_finset_sum_Icc s _ fun χ _ ↦ hInt_char χ]
    exact h1.trans_eq h2
  have hBound_nc :
      (∫ u : ℝ in Set.Icc X (3 * X), (symDiff2 (psiOneNonCoprime q) u η) ^ 2) ≤
        K_nc * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by
    have hconst_int :
        MeasureTheory.IntegrableOn
          (fun _ : ℝ ↦ ((12 * (q : ℝ) * Real.log (q : ℝ)) * η * X) ^ 2)
          (Set.Icc X (3 * X)) :=
      MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hm :
        (∫ u : ℝ in Set.Icc X (3 * X), (symDiff2 (psiOneNonCoprime q) u η) ^ 2) ≤
          ∫ _u : ℝ in Set.Icc X (3 * X), ((12 * (q : ℝ) * Real.log (q : ℝ)) * η * X) ^ 2 := by
      refine MeasureTheory.setIntegral_mono_on hInt_nc hconst_int measurableSet_Icc fun u hu ↦ ?_
      have habs := abs_symDiff2_psiOneNonCoprime_le (q := q) hX hu.1 hu.2 hη_pos hη2
      calc (symDiff2 (psiOneNonCoprime q) u η) ^ 2
          = |symDiff2 (psiOneNonCoprime q) u η| ^ 2 := (sq_abs _).symm
        _ ≤ ((12 * (q : ℝ) * Real.log (q : ℝ)) * η * X) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hvol : MeasureTheory.volume.real (Set.Icc X (3 * X)) = 2 * X := by
      rw [Real.volume_real_Icc_of_le (by linarith)]
      ring
    have hexp1 : Real.exp 1 ≤ X := (Real.exp_one_lt_d9.le).trans (by linarith)
    have hlog_ge1 : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hexp1
    have h1_le_logsq : 1 ≤ (Real.log X) ^ 2 := one_le_pow₀ hlog_ge1
    have h1_le_Xeta : 1 ≤ X * η := by
      have := mul_le_mul_of_nonneg_left hη1 hX_pos.le
      rwa [mul_one_div_cancel hX_pos.ne'] at this
    calc (∫ u : ℝ in Set.Icc X (3 * X), (symDiff2 (psiOneNonCoprime q) u η) ^ 2)
        ≤ ∫ _u : ℝ in Set.Icc X (3 * X), ((12 * (q : ℝ) * Real.log (q : ℝ)) * η * X) ^ 2 := hm
      _ = MeasureTheory.volume.real (Set.Icc X (3 * X)) *
            ((12 * (q : ℝ) * Real.log (q : ℝ)) * η * X) ^ 2 := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      _ = K_nc * X ^ 3 * η ^ 2 := by rw [hvol]; dsimp [K_nc]; ring
      _ = K_nc * X ^ 3 * η ^ 2 * 1 * 1 := by ring
      _ ≤ K_nc * X ^ 3 * η ^ 2 * (X * η) * (Real.log X) ^ 2 := by gcongr
      _ = K_nc * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by ring
  have hBound_psiOne := hK₀ X η hX hη1 hη2
  have hBound_chars :
      ∑ χ ∈ s, (∫ u : ℝ in Set.Icc X (3 * X), ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2) ≤
        K_chars * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by
    calc ∑ χ ∈ s, (∫ u : ℝ in Set.Icc X (3 * X), ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2)
        ≤ ∑ χ ∈ s, K_fn χ * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 :=
          Finset.sum_le_sum fun χ hχ ↦ hK_fn_bound χ hχ X η hX hη1 hη2
      _ = K_chars * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by
          dsimp [K_chars]; simp_rw [Finset.sum_mul]
  calc (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneModEqErr q a u η) ^ 2)
      ≤ 3 * (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2) +
          3 * (∫ u : ℝ in Set.Icc X (3 * X), (symDiff2 (psiOneNonCoprime q) u η) ^ 2) +
          3 * (s.card : ℝ) *
            ∑ χ ∈ s, (∫ u : ℝ in Set.Icc X (3 * X), ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2) :=
        hInt_mono
    _ ≤ 3 * (K₀ * X ^ 4 * η ^ 3 * (Real.log X) ^ 2) +
          3 * (K_nc * X ^ 4 * η ^ 3 * (Real.log X) ^ 2) +
          3 * (s.card : ℝ) * (K_chars * X ^ 4 * η ^ 3 * (Real.log X) ^ 2) := by
        gcongr
    _ = K_mod * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by dsimp [K_mod]; ring

private lemma psiModEq_sub_le_of_primeFree_mul_sq {q a : ℕ} {u η : ℝ}
    (hu : 1 ≤ u) (hη0 : 0 < η) (hη : η ≤ 1 / 4)
    (hno_primes : ∀ p : ℕ, p.Prime → p ≡ a [MOD q] → ¬(u < (p : ℝ) ∧ (p : ℝ) ≤ u * (1 + η) ^ 2)) :
    psiModEq q a (u * (1 + η) ^ 2) - psiModEq q a u ≤
      2 * (1 + η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 := by
  set b : ℝ := u * (1 + η) ^ 2
  have hu_pos : 0 < u := by linarith
  have h1η_ge : 1 ≤ 1 + η := by linarith
  have h1η_sq_ge : 1 ≤ (1 + η) ^ 2 := by nlinarith
  have hub : u ≤ b := le_mul_of_one_le_right hu_pos.le h1η_sq_ge
  have hb1 : 1 ≤ b := hu.trans hub
  have hb_pos : 0 < b := by linarith
  have h2b_eq : 2 * u * (1 + η) ^ 2 = 2 * b := by dsimp [b]; ring
  rw [h2b_eq]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_nonneg : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hlog2b_nonneg : 0 ≤ Real.log (2 * b) := Real.log_nonneg (by linarith)
  have hlogb_le_2b : Real.log b ≤ Real.log (2 * b) := Real.log_le_log hb_pos (by linarith)
  have hpsi_sub_theta_diff :
      psiModEq q a b - psiModEq q a u ≤
        (Chebyshev.psi b - Chebyshev.theta b) - (Chebyshev.psi u - Chebyshev.theta u) := by
    have hsub_mod :
        (Finset.Ioc 0 ⌊u⌋₊).filter (fun n ↦ n ≡ a [MOD q]) ⊆
          (Finset.Ioc 0 ⌊b⌋₊).filter (fun n ↦ n ≡ a [MOD q]) :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hub))
    have hmod_eq :
        psiModEq q a b - psiModEq q a u =
          ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊b⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
            ArithmeticFunction.vonMangoldt n := by
      unfold psiModEq
      rw [← Finset.sum_sdiff hsub_mod, add_sub_cancel_right]
      congr 1
      ext n
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hn0, hnb⟩, hmod⟩, hnot⟩
        refine ⟨⟨?_, hnb⟩, hmod⟩
        by_contra hle
        exact hnot ⟨⟨hn0, Nat.le_of_not_lt hle⟩, hmod⟩
      · rintro ⟨⟨hnu, hnb⟩, hmod⟩
        refine ⟨⟨⟨lt_of_le_of_lt (Nat.zero_le _) hnu, hnb⟩, hmod⟩, ?_⟩
        rintro ⟨⟨_, hle⟩, _⟩
        omega
    have hpsi_theta_eq : ∀ y : ℝ,
        Chebyshev.psi y - Chebyshev.theta y =
          ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n ↦ ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n := by
      intro y
      rw [Chebyshev.psi, Chebyshev.theta]
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊y⌋₊)
        Nat.Prime ArithmeticFunction.vonMangoldt).symm
      have hpr :
          ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt p =
            ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
      rw [hpr] at hsplit
      linarith
    have hsub_np :
        (Finset.Ioc 0 ⌊u⌋₊).filter (fun n ↦ ¬ n.Prime) ⊆
          (Finset.Ioc 0 ⌊b⌋₊).filter (fun n ↦ ¬ n.Prime) :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hub))
    have hnp_eq :
        (Chebyshev.psi b - Chebyshev.theta b) - (Chebyshev.psi u - Chebyshev.theta u) =
          ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊b⌋₊).filter (fun n ↦ ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n := by
      rw [hpsi_theta_eq b, hpsi_theta_eq u, ← Finset.sum_sdiff hsub_np, add_sub_cancel_right]
      congr 1
      ext n
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hn0, hnb⟩, hnp⟩, hnot⟩
        refine ⟨⟨?_, hnb⟩, hnp⟩
        by_contra hle
        exact hnot ⟨⟨hn0, Nat.le_of_not_lt hle⟩, hnp⟩
      · rintro ⟨⟨hnu, hnb⟩, hnp⟩
        refine ⟨⟨⟨lt_of_le_of_lt (Nat.zero_le _) hnu, hnb⟩, hnp⟩, ?_⟩
        rintro ⟨⟨_, hle⟩, _⟩
        omega
    rw [hmod_eq, hnp_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
    intro n hn
    have hm := Finset.mem_filter.mp hn
    have hioc := Finset.mem_Ioc.mp hm.1
    refine Finset.mem_filter.mpr ⟨hm.1, ?_⟩
    intro hn_pr
    have hu_lt_n : u < (n : ℝ) := by
      have h1 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
      have h2 : (⌊u⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hioc.1
      linarith
    have hn_le_b : (n : ℝ) ≤ b :=
      (Nat.cast_le.mpr hioc.2).trans (Nat.floor_le hb_pos.le)
    exact hno_primes n hn_pr hm.2 ⟨hu_lt_n, hn_le_b⟩
  set N : ℕ := ⌊Real.log b / Real.log 2⌋₊
  have hNa : ⌊Real.log u / Real.log 2⌋₊ ≤ N :=
    Nat.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log hu_pos hub) hlog2_pos.le)
  have hpsi_b :
      Chebyshev.psi b = ∑ k ∈ Finset.Icc 1 N, Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) :=
    Chebyshev.psi_eq_sum_theta' hb_pos.le le_rfl
  have hpsi_u :
      Chebyshev.psi u = ∑ k ∈ Finset.Icc 1 N, Chebyshev.theta (u ^ ((1 : ℝ) / (k : ℝ))) :=
    Chebyshev.psi_eq_sum_theta' hu_pos.le hNa
  by_cases hN0 : N = 0
  · have hIcc0 : Finset.Icc 1 0 = ∅ := by decide
    have hb0 : Chebyshev.psi b = 0 := by rw [hpsi_b, hN0, hIcc0, Finset.sum_empty]
    have hu0 : Chebyshev.psi u = 0 := by rw [hpsi_u, hN0, hIcc0, Finset.sum_empty]
    have htb0 : Chebyshev.theta b = 0 := by
      have h1 := Chebyshev.theta_nonneg b
      have h2 := Chebyshev.theta_le_psi b
      linarith
    have htu0 : Chebyshev.theta u = 0 := by
      have h1 := Chebyshev.theta_nonneg u
      have h2 := Chebyshev.theta_le_psi u
      linarith
    calc psiModEq q a b - psiModEq q a u
        ≤ (Chebyshev.psi b - Chebyshev.theta b) - (Chebyshev.psi u - Chebyshev.theta u) :=
          hpsi_sub_theta_diff
      _ = 0 := by linarith
      _ ≤ 2 * (1 + η * Real.sqrt u) * (Real.log (2 * b)) ^ 2 := by positivity
  · have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1_not : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
    have hdiff_theta_eq :
        (Chebyshev.psi b - Chebyshev.theta b) - (Chebyshev.psi u - Chebyshev.theta u) =
          ∑ k ∈ Finset.Icc 2 N,
            (Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
              Chebyshev.theta (u ^ ((1 : ℝ) / (k : ℝ)))) := by
      rw [hpsi_b, hpsi_u, hIcc, Finset.sum_insert h1_not, Finset.sum_insert h1_not]
      simp only [Nat.cast_one, div_one, Real.rpow_one]
      have hcancel :
          Chebyshev.theta b + ∑ x ∈ Finset.Icc 2 N, Chebyshev.theta (b ^ (1 / (x : ℝ))) -
              Chebyshev.theta b -
            (Chebyshev.theta u + ∑ x ∈ Finset.Icc 2 N, Chebyshev.theta (u ^ (1 / (x : ℝ))) -
              Chebyshev.theta u) =
            (∑ x ∈ Finset.Icc 2 N, Chebyshev.theta (b ^ (1 / (x : ℝ)))) -
              ∑ x ∈ Finset.Icc 2 N, Chebyshev.theta (u ^ (1 / (x : ℝ))) := by
        ring
      rw [hcancel, ← Finset.sum_sub_distrib]
    have hterm_le :
        ∀ k ∈ Finset.Icc 2 N,
          Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
            Chebyshev.theta (u ^ ((1 : ℝ) / (k : ℝ))) ≤
              (1 + η * Real.sqrt u) * Real.log (2 * b) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      set α : ℝ := (1 : ℝ) / (k : ℝ)
      have hα0 : 0 < α := by dsimp [α]; positivity
      have hα_half : α ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk_real
      have hα1 : α ≤ 1 := by linarith
      have hpow_le : (1 + η) ^ 2 ≤ (1 + η) ^ k := pow_le_pow_right₀ h1η_ge hk2
      have hb_le_pow : b ≤ u * (1 + η) ^ k := mul_le_mul_of_nonneg_left hpow_le hu_pos.le
      have hrpow_le : b ^ α ≤ u ^ α * (1 + η) := by
        calc b ^ α ≤ (u * (1 + η) ^ k) ^ α := Real.rpow_le_rpow hb_pos.le hb_le_pow hα0.le
          _ = u ^ α * ((1 + η) ^ k) ^ α := Real.mul_rpow hu_pos.le (by positivity)
          _ = u ^ α * (1 + η) := by
              congr 1
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + η)]
              have hkα : (k : ℝ) * α = 1 := by dsimp [α]; field_simp [hk_pos.ne']
              rw [hkα, Real.rpow_one]
      have hu_rpow_le_sqrt : u ^ α ≤ Real.sqrt u := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hu hα_half
      have hdiff_le : b ^ α - u ^ α ≤ η * Real.sqrt u := by
        calc b ^ α - u ^ α ≤ u ^ α * (1 + η) - u ^ α := sub_le_sub_right hrpow_le _
          _ = η * u ^ α := by ring
          _ ≤ η * Real.sqrt u := mul_le_mul_of_nonneg_left hu_rpow_le_sqrt hη0.le
      have hurpow_le : u ^ α ≤ b ^ α := Real.rpow_le_rpow hu_pos.le hub hα0.le
      have hfl_le : ⌊u ^ α⌋₊ ≤ ⌊b ^ α⌋₊ := Nat.floor_mono hurpow_le
      have hcard_le_real : ((Finset.Ioc ⌊u ^ α⌋₊ ⌊b ^ α⌋₊).card : ℝ) ≤ 1 + η * Real.sqrt u := by
        rw [Nat.card_Ioc, Nat.cast_sub hfl_le]
        have hfl_b : (⌊b ^ α⌋₊ : ℝ) ≤ b ^ α := Nat.floor_le (by positivity)
        have hu_fl : u ^ α < (⌊u ^ α⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (u ^ α)
        linarith
      rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
      have hsub :
          (Finset.Icc 0 ⌊u ^ α⌋₊).filter Nat.Prime ⊆
            (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime :=
        Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hfl_le)
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
      have hsdiff_sub :
          (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
              (Finset.Icc 0 ⌊u ^ α⌋₊).filter Nat.Prime ⊆
            Finset.Ioc ⌊u ^ α⌋₊ ⌊b ^ α⌋₊ := by
        intro p hp
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
        refine ⟨Nat.lt_of_not_le fun hle ↦ hp.2 ⟨⟨Nat.zero_le _, hle⟩, hp.1.2⟩, hp.1.1.2⟩
      have hpt_le :
          ∀ p ∈ (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
              (Finset.Icc 0 ⌊u ^ α⌋₊).filter Nat.Prime,
            Real.log (p : ℝ) ≤ Real.log (2 * b) := by
        intro p hp
        have hp_mem := Finset.mem_Ioc.mp (hsdiff_sub hp)
        have hp_le_2b : (p : ℝ) ≤ 2 * b := by
          have hp_fl : (p : ℝ) ≤ (⌊b ^ α⌋₊ : ℝ) := by exact_mod_cast hp_mem.2
          have hfl_b : (⌊b ^ α⌋₊ : ℝ) ≤ b ^ α := Nat.floor_le (by positivity)
          have hb_rpow : b ^ α ≤ b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 hα1
          have hb_le_2b : b ^ (1 : ℝ) ≤ 2 * b := by rw [Real.rpow_one]; linarith
          exact hp_fl.trans (hfl_b.trans hb_rpow |>.trans hb_le_2b)
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hp_mem.1
        exact Real.log_le_log hp_pos hp_le_2b
      calc
        ∑ p ∈ (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
            (Finset.Icc 0 ⌊u ^ α⌋₊).filter Nat.Prime, Real.log (p : ℝ)
          ≤ ∑ _p ∈ (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
              (Finset.Icc 0 ⌊u ^ α⌋₊).filter Nat.Prime, Real.log (2 * b) :=
            Finset.sum_le_sum hpt_le
        _ = (((Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
              (Finset.Icc 0 ⌊u ^ α⌋₊).filter Nat.Prime).card : ℝ) * Real.log (2 * b) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Finset.Ioc ⌊u ^ α⌋₊ ⌊b ^ α⌋₊).card : ℝ) * Real.log (2 * b) := by
            refine mul_le_mul_of_nonneg_right ?_ hlog2b_nonneg
            exact_mod_cast Finset.card_le_card hsdiff_sub
        _ ≤ (1 + η * Real.sqrt u) * Real.log (2 * b) :=
            mul_le_mul_of_nonneg_right hcard_le_real hlog2b_nonneg
    have hcard_le : ((Finset.Icc 2 N).card : ℝ) ≤ 2 * Real.log (2 * b) := by
      have hcardN : (Finset.Icc 2 N).card ≤ N := by rw [Nat.card_Icc]; omega
      have hcard_real : ((Finset.Icc 2 N).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcardN
      have hN_real : (N : ℝ) ≤ Real.log b / Real.log 2 :=
        Nat.floor_le (div_nonneg hlogb_nonneg hlog2_pos.le)
      have hhalf_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv_le : Real.log b / Real.log 2 ≤ 2 * Real.log b := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith
      exact hcard_real.trans (hN_real.trans (hdiv_le.trans (by linarith)))
    have hfac_nonneg : 0 ≤ (1 + η * Real.sqrt u) * Real.log (2 * b) := by positivity
    calc psiModEq q a b - psiModEq q a u
        ≤ (Chebyshev.psi b - Chebyshev.theta b) - (Chebyshev.psi u - Chebyshev.theta u) :=
          hpsi_sub_theta_diff
      _ = ∑ k ∈ Finset.Icc 2 N,
            (Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
              Chebyshev.theta (u ^ ((1 : ℝ) / (k : ℝ)))) := hdiff_theta_eq
      _ ≤ ∑ _k ∈ Finset.Icc 2 N, (1 + η * Real.sqrt u) * Real.log (2 * b) :=
          Finset.sum_le_sum hterm_le
      _ = ((Finset.Icc 2 N).card : ℝ) * ((1 + η * Real.sqrt u) * Real.log (2 * b)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.log (2 * b)) * ((1 + η * Real.sqrt u) * Real.log (2 * b)) :=
          mul_le_mul_of_nonneg_right hcard_le hfac_nonneg
      _ = 2 * (1 + η * Real.sqrt u) * (Real.log (2 * b)) ^ 2 := by ring

private lemma half_eta_sq_mul_sq_le_abs_symSecondDiffModEq_of_primeFree {q a : ℕ} [NeZero q]
    {X u η : ℝ}
    (hX : max ((2 : ℝ) ^ (48 : ℕ)) ((1024 * (Nat.totient q : ℝ)) ^ 4) ≤ X)
    (hu1 : X ≤ u) (hu2 : u ≤ 3 * X)
    (hη_lo : 32 * (Nat.totient q : ℝ) * (Real.log (8 * X)) ^ 2 / X ≤ η)
    (hη_hi : η ≤ 1 / 8)
    (hno_primes : ∀ p : ℕ, p.Prime → p ≡ a [MOD q] → ¬(u < (p : ℝ) ∧ (p : ℝ) ≤ u * (1 + η) ^ 2)) :
    (1 / 2) * η ^ 2 * u ^ 2 ≤ |symSecondDiffPsiOneModEqErr q a u η| := by
  set φ : ℝ := (Nat.totient q : ℝ)
  have hφ_ge1 : 1 ≤ φ := by
    dsimp [φ]
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφ_pos : 0 < φ := by linarith
  have hX48 : (2 : ℝ) ^ (48 : ℕ) ≤ X := (le_max_left _ _).trans hX
  have hXφ : (1024 * φ) ^ 4 ≤ X := (le_max_right _ _).trans hX
  have hX_pos : 0 < X := by
    have : (0 : ℝ) < (2 : ℝ) ^ (48 : ℕ) := by positivity
    linarith
  have hu_pos : 0 < u := lt_of_lt_of_le hX_pos hu1
  have hu1_ge : 1 ≤ u := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (48 : ℕ) := by norm_num
    linarith
  have h8X_gt1 : 1 < 8 * X := by
    have : (1 : ℝ) < 8 * (2 : ℝ) ^ (48 : ℕ) := by norm_num
    linarith
  have hlog8X_pos : 0 < Real.log (8 * X) := Real.log_pos h8X_gt1
  have hη_pos : 0 < η := by
    have hpos_lo : 0 < 32 * φ * (Real.log (8 * X)) ^ 2 / X := by positivity
    linarith
  have hη_le_quarter : η ≤ 1 / 4 := by linarith
  set delta2 : ℝ := symDiff2 (psiOneModEq q a) u η
  have herr_eq :
      symSecondDiffPsiOneModEqErr q a u η =
        φ * delta2 - (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η) := rfl
  have hΔ_upper :
      delta2 ≤ (1 + η) * η * u * (psiModEq q a (u * (1 + η) ^ 2) - psiModEq q a u) :=
    symDiff2_psiOneModEq_le_mul_psiModEq_sub hu_pos.le hη_pos.le
  have hpsi_diff := psiModEq_sub_le_of_primeFree_mul_sq hu1_ge hη_pos hη_le_quarter hno_primes
  have h2b_le_8X : 2 * u * (1 + η) ^ 2 ≤ 8 * X := by
    have hsq_le : (1 + η) ^ 2 ≤ 4 / 3 := by nlinarith
    calc 2 * u * (1 + η) ^ 2 ≤ 2 * (3 * X) * (4 / 3) :=
          mul_le_mul (by linarith) hsq_le (by positivity) (by positivity)
      _ = 8 * X := by ring
  have h2b_pos : 0 < 2 * u * (1 + η) ^ 2 := by positivity
  have h2b_ge1 : 1 ≤ 2 * u * (1 + η) ^ 2 := by
    have h1 : 1 ≤ (1 + η) ^ 2 := by nlinarith
    nlinarith
  have hlog_le_8X : Real.log (2 * u * (1 + η) ^ 2) ≤ Real.log (8 * X) :=
    Real.log_le_log h2b_pos h2b_le_8X
  have hlog_nonneg : 0 ≤ Real.log (2 * u * (1 + η) ^ 2) := Real.log_nonneg h2b_ge1
  have hlog_sq_le_8X : (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 ≤ (Real.log (8 * X)) ^ 2 :=
    sq_le_sq' (by linarith) hlog_le_8X
  set q8 : ℝ := (8 * X) ^ (1 / 8 : ℝ)
  have hq8_pos : 0 < q8 := by dsimp [q8]; positivity
  have hq8_pow : q8 ^ (8 : ℕ) = 8 * X := by
    dsimp [q8]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlog8X_le_8q8 : Real.log (8 * X) ≤ 8 * q8 := by
    calc Real.log (8 * X) = Real.log (q8 ^ (8 : ℕ)) := by rw [hq8_pow]
      _ = 8 * Real.log q8 := by rw [Real.log_pow]; norm_num
      _ ≤ 8 * (q8 - 1) := by linarith [Real.log_le_sub_one_of_pos hq8_pos]
      _ ≤ 8 * q8 := by linarith
  have hlog8X_sq_le : (Real.log (8 * X)) ^ 2 ≤ 64 * q8 ^ 2 := by
    calc (Real.log (8 * X)) ^ 2 ≤ (8 * q8) ^ 2 := sq_le_sq' (by linarith) hlog8X_le_8q8
      _ = 64 * q8 ^ 2 := by ring
  have hq8_sq : q8 ^ 2 = (8 : ℝ) ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by
    dsimp [q8]
    calc ((8 * X) ^ (1 / 8 : ℝ)) ^ 2
        = ((8 * X) ^ (1 / 8 : ℝ)) ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ = (8 * X) ^ ((1 / 8 : ℝ) * (2 : ℕ)) := by rw [← Real.rpow_mul (by positivity)]
      _ = (8 * X) ^ (1 / 4 : ℝ) := by norm_num
      _ = (8 : ℝ) ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hX_pos.le
  have h8_rpow : (8 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    calc (8 : ℝ) ^ (1 / 4 : ℝ) ≤ ((2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hX_quarter_ge : 1024 * φ ≤ X ^ (1 / 4 : ℝ) := by
    calc 1024 * φ = ((1024 * φ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ X ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hXφ (by norm_num)
  have hsqrtX_eq : Real.sqrt X = X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX_pos]; norm_num
  have hX4_nonneg : 0 ≤ X ^ (1 / 4 : ℝ) := by positivity
  have h2log_le_quarter_sqrt_u :
      2 * φ * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 ≤ (1 / 4) * Real.sqrt u := by
    have h1 : 2 * φ * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 ≤ 256 * φ * X ^ (1 / 4 : ℝ) := by
      calc 2 * φ * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2
          ≤ 2 * φ * (Real.log (8 * X)) ^ 2 := mul_le_mul_of_nonneg_left hlog_sq_le_8X (by positivity)
        _ ≤ 2 * φ * (64 * q8 ^ 2) := mul_le_mul_of_nonneg_left hlog8X_sq_le (by positivity)
        _ = 128 * φ * ((8 : ℝ) ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) := by rw [hq8_sq]; ring
        _ ≤ 128 * φ * (2 * X ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8_rpow hX4_nonneg) (by positivity)
        _ = 256 * φ * X ^ (1 / 4 : ℝ) := by ring
    have h2 : 256 * φ * X ^ (1 / 4 : ℝ) ≤ (1 / 4) * Real.sqrt X := by
      rw [hsqrtX_eq]
      calc 256 * φ * X ^ (1 / 4 : ℝ) = (1 / 4) * (1024 * φ * X ^ (1 / 4 : ℝ)) := by ring
        _ ≤ (1 / 4) * (X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX_quarter_ge hX4_nonneg) (by norm_num)
    have h3 : (1 / 4) * Real.sqrt X ≤ (1 / 4) * Real.sqrt u :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu1) (by norm_num)
    exact h1.trans (h2.trans h3)
  have hpiece1 : 2 * φ * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 ≤ (1 / 16) * η * u := by
    have hηX : 32 * φ * (Real.log (8 * X)) ^ 2 ≤ η * X := (div_le_iff₀ hX_pos).mp hη_lo
    calc 2 * φ * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2
        ≤ 2 * φ * (Real.log (8 * X)) ^ 2 := mul_le_mul_of_nonneg_left hlog_sq_le_8X (by positivity)
      _ ≤ (1 / 16) * (η * X) := by linarith
      _ = (1 / 16) * η * X := by ring
      _ ≤ (1 / 16) * η * u := mul_le_mul_of_nonneg_left hu1 (by positivity)
  have hpiece2 : 2 * φ * (η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 ≤ (1 / 4) * η * u := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
    calc 2 * φ * (η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2
        = η * Real.sqrt u * (2 * φ * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2) := by ring
      _ ≤ η * Real.sqrt u * ((1 / 4) * Real.sqrt u) :=
          mul_le_mul_of_nonneg_left h2log_le_quarter_sqrt_u (mul_nonneg hη_pos.le hsqrt_nonneg)
      _ = (1 / 4) * η * (Real.sqrt u * Real.sqrt u) := by ring
      _ = (1 / 4) * η * u := by rw [Real.mul_self_sqrt hu_pos.le]
  have hbound_eta_u :
      φ * (2 * (1 + η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2) ≤ (1 / 2) * η * u := by
    calc φ * (2 * (1 + η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2)
        = 2 * φ * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 +
            2 * φ * (η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 := by ring
      _ ≤ (1 / 16) * η * u + (1 / 4) * η * u := add_le_add hpiece1 hpiece2
      _ ≤ (1 / 2) * η * u := by
          have hηu : 0 ≤ η * u := by positivity
          calc (1 / 16) * η * u + (1 / 4) * η * u = (5 / 16) * (η * u) := by ring
            _ ≤ (1 / 2) * (η * u) := mul_le_mul_of_nonneg_right (by norm_num) hηu
            _ = (1 / 2) * η * u := by ring
  have hΔ_bound : φ * delta2 ≤ (1 / 2) * η ^ 2 * u ^ 2 * (1 + η) := by
    calc φ * delta2
        ≤ φ * ((1 + η) * η * u * (psiModEq q a (u * (1 + η) ^ 2) - psiModEq q a u)) :=
          mul_le_mul_of_nonneg_left hΔ_upper hφ_pos.le
      _ ≤ φ * ((1 + η) * η * u * (2 * (1 + η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpsi_diff (by positivity)) hφ_pos.le
      _ = (1 + η) * η * u * (φ * (2 * (1 + η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2)) := by
          ring
      _ ≤ (1 + η) * η * u * ((1 / 2) * η * u) :=
          mul_le_mul_of_nonneg_left hbound_eta_u (by positivity)
      _ = (1 / 2) * η ^ 2 * u ^ 2 * (1 + η) := by ring
  have herr_le : symSecondDiffPsiOneModEqErr q a u η ≤ -((1 / 2) * η ^ 2 * u ^ 2) := by
    rw [herr_eq]
    have hsq1 : (1 : ℝ) ≤ (1 + η) ^ 2 := one_le_pow₀ (by linarith)
    have hmul : (1 / 2) * η ^ 2 * u ^ 2 ≤ (1 / 2) * η ^ 2 * u ^ 2 * (1 + η) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hsq1
    have hmain :
        (1 / 2) * η ^ 2 * u ^ 2 * (1 + η) -
            (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η) =
          -((1 / 2) * η ^ 2 * u ^ 2 * (1 + η) ^ 2) := by ring
    calc φ * delta2 - (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η)
        ≤ (1 / 2) * η ^ 2 * u ^ 2 * (1 + η) -
            (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η) := sub_le_sub_right hΔ_bound _
      _ = -((1 / 2) * η ^ 2 * u ^ 2 * (1 + η) ^ 2) := hmain
      _ ≤ -((1 / 2) * η ^ 2 * u ^ 2) := neg_le_neg hmul
  exact (le_neg.mpr herr_le).trans (neg_le_abs _)

private lemma integrableOn_symSecondDiffPsiOneModEqErr_sq {q a : ℕ} {X η : ℝ}
    (hX : 0 ≤ X) (hη : 0 ≤ η) :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦ (symSecondDiffPsiOneModEqErr q a u η) ^ 2)
      (Set.Icc X (3 * X)) := by
  set B : ℝ := 3 * X * (1 + η) ^ 2
  let g : ℝ → ℝ := fun y ↦
    ∑ n ∈ (Finset.Ioc 0 ⌊B⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
      ArithmeticFunction.vonMangoldt n * max (y - (n : ℝ)) 0
  have hg_cont : Continuous g := continuous_finsetSum _ fun n _ ↦
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
  let F : ℝ → ℝ := fun u ↦
    ((Nat.totient q : ℝ) * symDiff2 g u η - (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η)) ^ 2
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun u : ℝ ↦ (Nat.totient q : ℝ) * symDiff2 g u η) :=
      continuous_const.mul (((hg_cont.comp (continuous_id.mul continuous_const)).sub
        (continuous_const.mul (hg_cont.comp (continuous_id.mul continuous_const)))).add
        (continuous_const.mul hg_cont))
    have h2 : Continuous (fun u : ℝ ↦ (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η)) :=
      ((((continuous_const.mul (continuous_id.pow 2)).mul continuous_const).mul
        continuous_const).mul continuous_const)
    exact (h1.sub h2).pow 2
  have hcongr : Set.EqOn (fun u : ℝ ↦ (symSecondDiffPsiOneModEqErr q a u η) ^ 2) F
      (Set.Icc X (3 * X)) := by
    intro u hu
    have h1 : (1 : ℝ) ≤ 1 + η := by linarith
    have h2 : 1 + η ≤ (1 + η) ^ 2 := by nlinarith
    have hu_le1 : u ≤ B := by
      dsimp [B]
      calc u ≤ 3 * X := hu.2
        _ ≤ 3 * X * (1 + η) ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
    have hu_le2 : u * (1 + η) ≤ B := by
      dsimp [B]
      calc u * (1 + η) ≤ (3 * X) * (1 + η) := mul_le_mul_of_nonneg_right hu.2 (by linarith)
        _ ≤ 3 * X * (1 + η) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hu_le3 : u * (1 + η) ^ 2 ≤ B := by
      dsimp [B]; exact mul_le_mul_of_nonneg_right hu.2 (by positivity)
    dsimp [F]
    unfold symSecondDiffPsiOneModEqErr symDiff2 psiOneModEq
    rw [sum_filter_eq_sum_max _ hu_le3, sum_filter_eq_sum_max _ hu_le2,
      sum_filter_eq_sum_max _ hu_le1]
  exact (hF_cont.continuousOn.congr hcongr).integrableOn_compact isCompact_Icc

/-! ### Main Theorems (`T54.1`–`T54.2`) -/

open Classical in
/-- **T54.1 (Zero-Bridge `O_q((log 2X)²)` Dyadic-Shell Modular Counterexample Sparsity)**:
Under solved GRH (`[Fact DirichletLNonvanishingRightOfHalf]`), for every coprime progression `p ≡ a [MOD q]`,
there exists `C ≥ 0` such that every dyadic shell `X ≤ p_k(q,a) < 2 * X` (`X ≥ 2`) contains at most
`C * (log (2 * X))^2` modular Andrica counterexamples! -/
theorem exists_card_not_andricaModEqAt_shell_le_log_sq_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (X : ℝ), 2 ≤ X →
      ((Finset.filter
          (fun k ↦ X ≤ (nthPrimeModEq q a k : ℝ) ∧ (nthPrimeModEq q a k : ℝ) < 2 * X ∧
            ¬ AndricaModEqAt q a k)
          (Finset.range N)).card : ℝ) ≤ C * (Real.log (2 * X)) ^ 2 := by
  have hGRH : DirichletLNonvanishingRightOfHalf := Fact.out
  obtain ⟨K_mod, hK_mod_pos, hL2⟩ :=
    exists_symSecondDiffPsiOneModEqErr_L2 ha hGRH fun _ χ hχ ↦ by
      simpa [symSecondDiffPsiOneChar] using
        exists_char_symSecondDiff_sharp_L2_of_factorization χ
          (fun hx ↦ psiOneChar_eq_smoothedPerron_vertical_two hχ hx)
          (exists_quarterLine_zero_factorization_of_char_grh hχ hGRH)
  set φ : ℝ := (Nat.totient q : ℝ)
  have hφ_ge1 : 1 ≤ φ := by
    dsimp [φ]
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφ_pos : 0 < φ := by linarith
  set X_cut : ℝ := max ((2 : ℝ) ^ (56 : ℕ)) ((16384 * φ) ^ 4)
  set M_fin : ℕ := ⌊2 * X_cut⌋₊ + 1
  set C : ℝ := max (M_fin : ℝ) (64 * K_mod)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC_nn, fun N X hX2 ↦ ?_⟩
  set sh : Finset ℕ :=
    Finset.filter
      (fun k ↦ X ≤ (nthPrimeModEq q a k : ℝ) ∧ (nthPrimeModEq q a k : ℝ) < 2 * X ∧
        ¬ AndricaModEqAt q a k)
      (Finset.range N)
  have hX_pos : 0 < X := by linarith
  have h2X_ge4 : (4 : ℝ) ≤ 2 * X := by linarith
  have hlog2X_gt_one : 1 < Real.log (2 * X) := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have h1 : 1 < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : Real.log 4 ≤ Real.log (2 * X) := Real.log_le_log (by norm_num) h2X_ge4
    linarith
  have hlog2X_ge1 : 1 ≤ Real.log (2 * X) := hlog2X_gt_one.le
  have hlog2X_sq_ge1 : 1 ≤ (Real.log (2 * X)) ^ 2 := one_le_pow₀ hlog2X_ge1
  have hinf := Nat.infinite_setOfPred_prime_and_modEq (NeZero.ne q) ha
  by_cases hX_lt : X < X_cut
  · have hsh_sub : sh ⊆ Finset.range M_fin := by
      intro k hk
      have hk_lt : (nthPrimeModEq q a k : ℝ) < 2 * X := (Finset.mem_filter.mp hk).2.2.1
      have hk_lt_cut : (nthPrimeModEq q a k : ℝ) < 2 * X_cut := by linarith
      have hk_lt_fl : nthPrimeModEq q a k < M_fin := by
        have h1 : (nthPrimeModEq q a k : ℝ) < (M_fin : ℝ) := by
          dsimp [M_fin]
          push_cast
          exact hk_lt_cut.trans (Nat.lt_floor_add_one (2 * X_cut))
        exact Nat.cast_lt.mp h1
      have hk_le_p : k ≤ nthPrimeModEq q a k := (Nat.nth_strictMono hinf).id_le k
      exact Finset.mem_range.mpr (lt_of_le_of_lt hk_le_p hk_lt_fl)
    have hcard_le : (sh.card : ℝ) ≤ (M_fin : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsh_sub).trans (Finset.card_range M_fin).le
    have hM_le_C : (M_fin : ℝ) ≤ C := le_max_left _ _
    calc (sh.card : ℝ)
        ≤ (M_fin : ℝ) := hcard_le
      _ ≤ C := hM_le_C
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (Real.log (2 * X)) ^ 2 := mul_le_mul_of_nonneg_left hlog2X_sq_ge1 hC_nn
  · push Not at hX_lt
    have hX_56 : (2 : ℝ) ^ (56 : ℕ) ≤ X := (le_max_left _ _).trans hX_lt
    have hX_16384 : (16384 * φ) ^ 4 ≤ X := (le_max_right _ _).trans hX_lt
    have hX_100k : 100000 ≤ X := by
      have : (100000 : ℝ) ≤ (2 : ℝ) ^ (56 : ℕ) := by norm_num
      linarith
    have hX_48 : (2 : ℝ) ^ (48 : ℕ) ≤ X := by
      have : (2 : ℝ) ^ (48 : ℕ) ≤ (2 : ℝ) ^ (56 : ℕ) := by norm_num
      linarith
    have hX_1024 : (1024 * φ) ^ 4 ≤ X := by
      have h1 : (1024 * φ) ^ 4 ≤ (16384 * φ) ^ 4 := by
        refine pow_le_pow_left₀ (by positivity) (by linarith) 4
      exact h1.trans hX_16384
    have hX_big : max ((2 : ℝ) ^ (48 : ℕ)) ((1024 * φ) ^ 4) ≤ X := max_le hX_48 hX_1024
    have hsqrtX_ge28 : (2 : ℝ) ^ (28 : ℕ) ≤ Real.sqrt X := by
      have h28 : Real.sqrt ((2 : ℝ) ^ (56 : ℕ)) = (2 : ℝ) ^ (28 : ℕ) := by
        have hpow : ((2 : ℝ) ^ (28 : ℕ)) ^ 2 = (2 : ℝ) ^ (56 : ℕ) := by ring
        rw [← hpow, Real.sqrt_sq (by positivity)]
      rw [← h28]
      exact Real.sqrt_le_sqrt hX_56
    have hsqrtX_ge4 : 4 ≤ Real.sqrt X := by
      have : (4 : ℝ) ≤ (2 : ℝ) ^ (28 : ℕ) := by norm_num
      linarith
    have hsqrtX_pos : 0 < Real.sqrt X := by linarith
    have h4sqrt_le_X : 4 * Real.sqrt X ≤ X := by
      calc 4 * Real.sqrt X ≤ Real.sqrt X * Real.sqrt X :=
            mul_le_mul_of_nonneg_right hsqrtX_ge4 hsqrtX_pos.le
        _ = X := Real.mul_self_sqrt hX_pos.le
    set η : ℝ := 1 / (4 * Real.sqrt X)
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have hη_lo_1 : 1 / X ≤ η :=
      one_div_le_one_div_of_le (by positivity) h4sqrt_le_X
    have hη_hi_8 : η ≤ 1 / 8 := by
      dsimp [η]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hη_hi_4 : η ≤ 1 / 4 := by linarith
    have hη_hi_2 : η ≤ 1 / 2 := by linarith
    have hη_lo_32 : 32 * φ * (Real.log (8 * X)) ^ 2 / X ≤ η := by
      set q8 : ℝ := (8 * X) ^ (1 / 8 : ℝ)
      have hq8_pos : 0 < q8 := by dsimp [q8]; positivity
      have hq8_pow : q8 ^ (8 : ℕ) = 8 * X := by
        dsimp [q8]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have hlog8X_pos : 0 < Real.log (8 * X) := Real.log_pos (by linarith)
      have hlog8X_le_8q8 : Real.log (8 * X) ≤ 8 * q8 := by
        calc Real.log (8 * X) = Real.log (q8 ^ (8 : ℕ)) := by rw [hq8_pow]
          _ = 8 * Real.log q8 := by rw [Real.log_pow]; norm_num
          _ ≤ 8 * (q8 - 1) := by linarith [Real.log_le_sub_one_of_pos hq8_pos]
          _ ≤ 8 * q8 := by linarith
      have hlog8X_sq_le : (Real.log (8 * X)) ^ 2 ≤ 64 * q8 ^ 2 := by
        calc (Real.log (8 * X)) ^ 2 ≤ (8 * q8) ^ 2 := sq_le_sq' (by linarith) hlog8X_le_8q8
          _ = 64 * q8 ^ 2 := by ring
      have hq8_sq : q8 ^ 2 = (8 : ℝ) ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by
        dsimp [q8]
        calc ((8 * X) ^ (1 / 8 : ℝ)) ^ 2
            = ((8 * X) ^ (1 / 8 : ℝ)) ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
          _ = (8 * X) ^ ((1 / 8 : ℝ) * (2 : ℕ)) := by rw [← Real.rpow_mul (by positivity)]
          _ = (8 * X) ^ (1 / 4 : ℝ) := by norm_num
          _ = (8 : ℝ) ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hX_pos.le
      have h8_rpow : (8 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc (8 : ℝ) ^ (1 / 4 : ℝ) ≤ ((2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          _ = 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hX_quarter_ge : 16384 * φ ≤ X ^ (1 / 4 : ℝ) := by
        calc 16384 * φ = ((16384 * φ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              norm_num
          _ ≤ X ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hX_16384 (by norm_num)
      have hsqrtX_eq : Real.sqrt X = X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX_pos]; norm_num
      have hX4_nonneg : 0 ≤ X ^ (1 / 4 : ℝ) := by positivity
      have hnum_le : 32 * φ * (Real.log (8 * X)) ^ 2 ≤ (1 / 4) * Real.sqrt X := by
        calc 32 * φ * (Real.log (8 * X)) ^ 2
            ≤ 32 * φ * (64 * q8 ^ 2) := mul_le_mul_of_nonneg_left hlog8X_sq_le (by positivity)
          _ = 2048 * φ * ((8 : ℝ) ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) := by rw [hq8_sq]; ring
          _ ≤ 2048 * φ * (2 * X ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8_rpow hX4_nonneg) (by positivity)
          _ = (1 / 4) * (16384 * φ * X ^ (1 / 4 : ℝ)) := by ring
          _ ≤ (1 / 4) * (X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX_quarter_ge hX4_nonneg)
                (by norm_num)
          _ = (1 / 4) * Real.sqrt X := by rw [hsqrtX_eq]
      have hdiv_eq : ((1 / 4) * Real.sqrt X) / X = η := by
        dsimp [η]
        rw [div_eq_div_iff hX_pos.ne' (by positivity)]
        nlinarith [Real.mul_self_sqrt hX_pos.le]
      calc 32 * φ * (Real.log (8 * X)) ^ 2 / X
          ≤ ((1 / 4) * Real.sqrt X) / X := div_le_div_of_nonneg_right hnum_le hX_pos.le
        _ = η := hdiv_eq
    have hL2_X := hL2 X η hX_100k hη_lo_1 hη_hi_2
    have hgap_ge : ∀ k ∈ sh,
        (nthPrimeModEq q a k : ℝ) + 2 * Real.sqrt X < (nthPrimeModEq q a (k + 1) : ℝ) := by
      intro k hk
      have hk_mem := Finset.mem_filter.mp hk
      have hk_X : X ≤ (nthPrimeModEq q a k : ℝ) := hk_mem.2.1
      have hnot : ¬ AndricaModEqAt q a k := hk_mem.2.2.2
      have hge1 : 1 ≤ andricaDiffModEq q a k := by
        unfold AndricaModEqAt at hnot
        exact not_lt.mp hnot
      have hlt_div : 1 < (primeGapModEq q a k : ℝ) / (2 * Real.sqrt (nthPrimeModEq q a k : ℝ)) :=
        lt_of_le_of_lt hge1 (andricaDiffModEq_lt_primeGapModEq_div_two_sqrt ha)
      have hp_pos : (0 : ℝ) < (nthPrimeModEq q a k : ℝ) := by linarith
      have hden_pos : 0 < 2 * Real.sqrt (nthPrimeModEq q a k : ℝ) := by positivity
      have h2sqrt_p : 2 * Real.sqrt (nthPrimeModEq q a k : ℝ) < (primeGapModEq q a k : ℝ) := by
        simpa using (lt_div_iff₀ hden_pos).mp hlt_div
      have hsqrt_le : Real.sqrt X ≤ Real.sqrt (nthPrimeModEq q a k : ℝ) := Real.sqrt_le_sqrt hk_X
      have hgap_eq : (primeGapModEq q a k : ℝ) =
          (nthPrimeModEq q a (k + 1) : ℝ) - (nthPrimeModEq q a k : ℝ) := by
        unfold primeGapModEq
        rw [Nat.cast_sub (nthPrimeModEq_lt_succ ha k).le]
      linarith
    let I : ℕ → Set ℝ := fun k ↦
      Set.Icc ((nthPrimeModEq q a k : ℝ) + 1) ((nthPrimeModEq q a k : ℝ) + (1 / 2) * Real.sqrt X)
    have hI_sub : ∀ k ∈ sh, I k ⊆ Set.Icc X (3 * X) := by
      intro k hk u hu
      have hk_mem := Finset.mem_filter.mp hk
      have hk_X : X ≤ (nthPrimeModEq q a k : ℝ) := hk_mem.2.1
      have hk_2X : (nthPrimeModEq q a k : ℝ) < 2 * X := hk_mem.2.2.1
      refine ⟨by linarith [hu.1], ?_⟩
      linarith [hu.2, h4sqrt_le_X]
    have hI_disj : Set.Pairwise (↑sh : Set ℕ) (fun k₁ k₂ ↦ Disjoint (I k₁) (I k₂)) := by
      intro k₁ hk₁ k₂ hk₂ hne
      rw [Set.disjoint_left]
      intro u hu₁ hu₂
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hsucc : k₁ + 1 ≤ k₂ := hlt
        have hp_le : (nthPrimeModEq q a (k₁ + 1) : ℝ) ≤ (nthPrimeModEq q a k₂ : ℝ) := by
          exact_mod_cast (Nat.nth_strictMono hinf).monotone hsucc
        have hgap1 := hgap_ge k₁ hk₁
        linarith [hu₁.2, hu₂.1]
      · have hsucc : k₂ + 1 ≤ k₁ := hlt
        have hp_le : (nthPrimeModEq q a (k₂ + 1) : ℝ) ≤ (nthPrimeModEq q a k₁ : ℝ) := by
          exact_mod_cast (Nat.nth_strictMono hinf).monotone hsucc
        have hgap2 := hgap_ge k₂ hk₂
        linarith [hu₂.2, hu₁.1]
    have hI_lower :
        ∀ k ∈ sh, ∀ u ∈ I k, (1 / 4) * η ^ 4 * X ^ 4 ≤ (symSecondDiffPsiOneModEqErr q a u η) ^ 2 := by
      intro k hk u hu
      have hu_sub := hI_sub k hk hu
      have hu1 : X ≤ u := hu_sub.1
      have hu2 : u ≤ 3 * X := hu_sub.2
      have hk_2X : (nthPrimeModEq q a k : ℝ) < 2 * X := (Finset.mem_filter.mp hk).2.2.1
      have hu_lt_next : u * (1 + η) ^ 2 < (nthPrimeModEq q a (k + 1) : ℝ) := by
        have hquad : 2 * η + η ^ 2 ≤ (9 / 4) * η := by
          have hsq : η ^ 2 ≤ (1 / 4) * η := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right hη_hi_4 hη_pos.le
          linarith
        have hu_le_94 : u ≤ (9 / 4) * X := by linarith [hu.2, h4sqrt_le_X]
        have hmul_bound : u * (2 * η + η ^ 2) ≤ (81 / 64) * Real.sqrt X := by
          have h1 : u * (2 * η + η ^ 2) ≤ ((9 / 4) * X) * ((9 / 4) * η) :=
            mul_le_mul hu_le_94 hquad (by positivity) (by positivity)
          have h2 : ((9 / 4) * X) * ((9 / 4) * η) = (81 / 64) * Real.sqrt X := by
            dsimp [η]
            calc ((9 / 4) * X) * ((9 / 4) * (1 / (4 * Real.sqrt X)))
                = (81 / 64) * (X / Real.sqrt X) := by ring
              _ = (81 / 64) * Real.sqrt X := by
                  congr 1
                  rw [div_eq_iff hsqrtX_pos.ne']
                  exact (Real.mul_self_sqrt hX_pos.le).symm
          linarith
        have hgapk := hgap_ge k hk
        calc u * (1 + η) ^ 2 = u + u * (2 * η + η ^ 2) := by ring
          _ ≤ ((nthPrimeModEq q a k : ℝ) + (1 / 2) * Real.sqrt X) + (81 / 64) * Real.sqrt X :=
              add_le_add hu.2 hmul_bound
          _ = (nthPrimeModEq q a k : ℝ) + (113 / 64) * Real.sqrt X := by ring
          _ < (nthPrimeModEq q a k : ℝ) + 2 * Real.sqrt X := by linarith
          _ < (nthPrimeModEq q a (k + 1) : ℝ) := hgapk
      have hno_primes : ∀ p : ℕ, p.Prime → p ≡ a [MOD q] →
          ¬(u < (p : ℝ) ∧ (p : ℝ) ≤ u * (1 + η) ^ 2) := by
        intro p hp hmod ⟨_, hpb⟩
        have hp_gt : nthPrimeModEq q a k < p := by
          have : (nthPrimeModEq q a k : ℝ) < (p : ℝ) := by linarith [hu.1]
          exact_mod_cast this
        have hp_lt : p < nthPrimeModEq q a (k + 1) := by
          exact_mod_cast hpb.trans_lt hu_lt_next
        have hle_next : nthPrimeModEq q a (k + 1) ≤ p :=
          (Nat.nth_add_one_le_iff hinf ⟨hp, hmod⟩).mpr hp_gt
        omega
      have habs :=
        half_eta_sq_mul_sq_le_abs_symSecondDiffModEq_of_primeFree
          hX_big hu1 hu2 hη_lo_32 hη_hi_8 hno_primes
      have hlow : (1 / 2) * η ^ 2 * X ^ 2 ≤ |symSecondDiffPsiOneModEqErr q a u η| := by
        have hX_sq_le : X ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hX_pos.le hu1 2
        calc (1 / 2) * η ^ 2 * X ^ 2 ≤ (1 / 2) * η ^ 2 * u ^ 2 :=
              mul_le_mul_of_nonneg_left hX_sq_le (by positivity)
          _ ≤ |symSecondDiffPsiOneModEqErr q a u η| := habs
      calc (1 / 4) * η ^ 4 * X ^ 4 = ((1 / 2) * η ^ 2 * X ^ 2) ^ 2 := by ring
        _ ≤ |symSecondDiffPsiOneModEqErr q a u η| ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2
        _ = (symSecondDiffPsiOneModEqErr q a u η) ^ 2 := sq_abs _
    have hf_int :
        MeasureTheory.IntegrableOn (fun u : ℝ ↦ (symSecondDiffPsiOneModEqErr q a u η) ^ 2)
          (Set.Icc X (3 * X)) :=
      integrableOn_symSecondDiffPsiOneModEqErr_sq hX_pos.le hη_pos.le
    have hI_int_lb :
        ∀ k ∈ sh, ((1 / 4) * Real.sqrt X) * ((1 / 4) * η ^ 4 * X ^ 4) ≤
          ∫ u : ℝ in I k, (symSecondDiffPsiOneModEqErr q a u η) ^ 2 := by
      intro k hk
      have hle_ab :
          (nthPrimeModEq q a k : ℝ) + 1 ≤ (nthPrimeModEq q a k : ℝ) + (1 / 2) * Real.sqrt X := by
        linarith
      have hvol_ne_top : MeasureTheory.volume (I k) ≠ ⊤ := by
        dsimp [I]
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_ne_top
      have hvol_real : (1 / 4) * Real.sqrt X ≤ MeasureTheory.volume.real (I k) := by
        dsimp [I]
        rw [Real.volume_real_Icc_of_le hle_ab]
        linarith
      have hset := MeasureTheory.setIntegral_ge_of_const_le_real measurableSet_Icc hvol_ne_top
        (hI_lower k hk) (hf_int.mono_set (hI_sub k hk))
      calc ((1 / 4) * Real.sqrt X) * ((1 / 4) * η ^ 4 * X ^ 4)
          = ((1 / 4) * η ^ 4 * X ^ 4) * ((1 / 4) * Real.sqrt X) := by ring
        _ ≤ ((1 / 4) * η ^ 4 * X ^ 4) * MeasureTheory.volume.real (I k) :=
            mul_le_mul_of_nonneg_left hvol_real (by positivity)
        _ ≤ ∫ u : ℝ in I k, (symSecondDiffPsiOneModEqErr q a u η) ^ 2 := hset
    have hsum_int :
        (sh.card : ℝ) * (((1 / 4) * Real.sqrt X) * ((1 / 4) * η ^ 4 * X ^ 4)) ≤
          ∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneModEqErr q a u η) ^ 2 := by
      have h1 :
          (sh.card : ℝ) * (((1 / 4) * Real.sqrt X) * ((1 / 4) * η ^ 4 * X ^ 4)) ≤
            ∑ k ∈ sh, ∫ u : ℝ in I k, (symSecondDiffPsiOneModEqErr q a u η) ^ 2 := by
        calc (sh.card : ℝ) * (((1 / 4) * Real.sqrt X) * ((1 / 4) * η ^ 4 * X ^ 4))
            = ∑ _k ∈ sh, (((1 / 4) * Real.sqrt X) * ((1 / 4) * η ^ 4 * X ^ 4)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ k ∈ sh, ∫ u : ℝ in I k, (symSecondDiffPsiOneModEqErr q a u η) ^ 2 :=
                Finset.sum_le_sum hI_int_lb
      have h2 :
          ∑ k ∈ sh, ∫ u : ℝ in I k, (symSecondDiffPsiOneModEqErr q a u η) ^ 2 =
            ∫ u : ℝ in ⋃ k ∈ sh, I k, (symSecondDiffPsiOneModEqErr q a u η) ^ 2 := by
        symm
        exact MeasureTheory.integral_biUnion_finset sh (fun _ _ ↦ measurableSet_Icc)
          hI_disj (fun k hk ↦ hf_int.mono_set (hI_sub k hk))
      have h3 :
          ∫ u : ℝ in ⋃ k ∈ sh, I k, (symSecondDiffPsiOneModEqErr q a u η) ^ 2 ≤
            ∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneModEqErr q a u η) ^ 2 := by
        refine MeasureTheory.setIntegral_mono_set hf_int
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Filter.Eventually.of_forall ?_)
        intro u hu
        simp only [Set.mem_iUnion, exists_prop] at hu
        rcases hu with ⟨k, hk, huk⟩
        exact hI_sub k hk huk
      exact h1.trans (h2.le.trans h3)
    have hsqrt_mul_η : Real.sqrt X * η = 1 / 4 := by
      dsimp [η]
      rw [mul_one_div, div_eq_iff (by positivity : (4 * Real.sqrt X) ≠ 0)]
      ring
    have hLHS_eq :
        (sh.card : ℝ) * (((1 / 4) * Real.sqrt X) * ((1 / 4) * η ^ 4 * X ^ 4)) =
          ((sh.card : ℝ) / 64) * (X ^ 4 * η ^ 3) := by
      calc (sh.card : ℝ) * (((1 / 4) * Real.sqrt X) * ((1 / 4) * η ^ 4 * X ^ 4))
          = (sh.card : ℝ) * (Real.sqrt X * η / 16) * (X ^ 4 * η ^ 3) := by ring
        _ = (sh.card : ℝ) * ((1 / 4) / 16) * (X ^ 4 * η ^ 3) := by rw [hsqrt_mul_η]
        _ = ((sh.card : ℝ) / 64) * (X ^ 4 * η ^ 3) := by ring
    have hcomb :
        ((sh.card : ℝ) / 64) * (X ^ 4 * η ^ 3) ≤
          (K_mod * (Real.log X) ^ 2) * (X ^ 4 * η ^ 3) := by
      have hRHS_eq : K_mod * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 =
          (K_mod * (Real.log X) ^ 2) * (X ^ 4 * η ^ 3) := by ring
      linarith [hsum_int, hL2_X, hLHS_eq, hRHS_eq]
    have hfac_pos : 0 < X ^ 4 * η ^ 3 := by positivity
    have hdiv_le : (sh.card : ℝ) / 64 ≤ K_mod * (Real.log X) ^ 2 :=
      le_of_mul_le_mul_right hcomb hfac_pos
    have hlogX_nonneg : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hlogX_le : Real.log X ≤ Real.log (2 * X) := Real.log_le_log hX_pos (by linarith)
    have hlogX_sq_le : (Real.log X) ^ 2 ≤ (Real.log (2 * X)) ^ 2 :=
      sq_le_sq' (by linarith) hlogX_le
    have h64_le_C : 64 * K_mod ≤ C := le_max_right _ _
    calc (sh.card : ℝ)
        ≤ 64 * K_mod * (Real.log X) ^ 2 := by linarith
      _ ≤ 64 * K_mod * (Real.log (2 * X)) ^ 2 :=
          mul_le_mul_of_nonneg_left hlogX_sq_le (by positivity)
      _ ≤ C * (Real.log (2 * X)) ^ 2 :=
          mul_le_mul_of_nonneg_right h64_le_C (by positivity)

open Classical in
/-- **T54.2 (Zero-Bridge Global All-`N` `O_q((log 2p_N(q,a))³)` Modular Counterexample Sparsity)**:
Sums `exists_card_not_andricaModEqAt_shell_le_log_sq_of_solvedGRH` over dyadic shells `X_j = 2 * 2^j`,
shaving a full `log p_N(q,a)` power off `exists_card_not_andricaModEqAt_range_le_log_pow_four_of_solvedGRH`
(`T48.7`) across **every** coprime progression `p ≡ a [MOD q]` and **every** `N : ℕ`! -/
theorem exists_card_not_andricaModEqAt_range_le_log_cube_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (Finset.range N)).card : ℝ) ≤
        C * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 3 := by
  obtain ⟨C₀, hC₀_nn, hshell⟩ := exists_card_not_andricaModEqAt_shell_le_log_sq_of_solvedGRH ha
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₀ / Real.log 2, by positivity, fun N ↦ ?_⟩
  set L : ℕ := Nat.log 2 (nthPrimeModEq q a N / 2)
  let shell : ℕ → Finset ℕ := fun j ↦
    Finset.filter
      (fun k ↦
        ((2 * 2 ^ j : ℕ) : ℝ) ≤ (nthPrimeModEq q a k : ℝ) ∧
          (nthPrimeModEq q a k : ℝ) < 2 * ((2 * 2 ^ j : ℕ) : ℝ) ∧
          ¬ AndricaModEqAt q a k)
      (Finset.range N)
  have hqN_ne : nthPrimeModEq q a N / 2 ≠ 0 :=
    (Nat.div_pos (two_le_nthPrimeModEq ha N) (by norm_num)).ne'
  have hsub :
      Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (Finset.range N) ⊆
        (Finset.range (L + 1)).biUnion shell := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkN, hnot⟩
    have hk_ge : 2 ≤ nthPrimeModEq q a k := two_le_nthPrimeModEq ha k
    have hk_lt_N : nthPrimeModEq q a k < nthPrimeModEq q a N :=
      (Nat.nth_lt_nth (Nat.infinite_setOfPred_prime_and_modEq (NeZero.ne q) ha)).mpr hkN
    set qk : ℕ := nthPrimeModEq q a k / 2
    have hqk_ne : qk ≠ 0 := (Nat.div_pos hk_ge (by norm_num)).ne'
    set j : ℕ := Nat.log 2 qk
    have hj_le_L : j ≤ L :=
      Nat.le_log_of_pow_le (by norm_num)
        ((Nat.pow_log_le_self 2 hqk_ne).trans (Nat.div_le_div_right hk_lt_N.le))
    have hpow_le_qk : 2 ^ j ≤ qk := Nat.pow_log_le_self 2 hqk_ne
    have hqk_lt_pow : qk < 2 ^ (j + 1) :=
      (Nat.log_lt_iff_lt_pow (by norm_num) hqk_ne).mp (Nat.lt_succ_self j)
    have hlow_nat : 2 * 2 ^ j ≤ nthPrimeModEq q a k :=
      (Nat.mul_le_mul_left 2 hpow_le_qk).trans (Nat.mul_div_le (nthPrimeModEq q a k) 2)
    have hhigh_nat : nthPrimeModEq q a k < 2 * (2 * 2 ^ j) := by
      have hrem : nthPrimeModEq q a k < 2 * (qk + 1) := by
        have hdiv := Nat.div_add_mod (nthPrimeModEq q a k) 2
        have hmod := Nat.mod_lt (nthPrimeModEq q a k) (by norm_num : 0 < 2)
        change 2 * qk + nthPrimeModEq q a k % 2 = nthPrimeModEq q a k at hdiv
        linarith
      have hmul : 2 * (qk + 1) ≤ 2 * (2 ^ (j + 1)) :=
        Nat.mul_le_mul_left 2 hqk_lt_pow
      have hpow : 2 * (2 ^ (j + 1)) = 2 * (2 * 2 ^ j) := by
        rw [pow_succ']
      linarith
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_L), ?_⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hkN, by exact_mod_cast hlow_nat, by exact_mod_cast hhigh_nat, hnot⟩
  have hcard_le :
      ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (Finset.range N)).card : ℝ) ≤
        ∑ j ∈ Finset.range (L + 1), ((shell j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hshell_bound :
      ∀ j ∈ Finset.range (L + 1),
        ((shell j).card : ℝ) ≤ C₀ * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 2 := by
    intro j hj
    have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    set X : ℝ := ((2 * 2 ^ j : ℕ) : ℝ)
    have hX_ge_2 : (2 : ℝ) ≤ X := by
      have hpow_ge : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      have hnat : 2 ≤ 2 * 2 ^ j := Nat.le_mul_of_pos_right 2 hpow_ge
      simpa [X] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hX_pos : 0 < X := by linarith
    have hsh := hshell N X hX_ge_2
    have hX_le_N : X ≤ (nthPrimeModEq q a N : ℝ) := by
      have hpow_le : 2 ^ j ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hjL
      have hL_le : 2 ^ L ≤ nthPrimeModEq q a N / 2 := Nat.pow_log_le_self 2 hqN_ne
      have hnat : 2 * 2 ^ j ≤ nthPrimeModEq q a N :=
        (Nat.mul_le_mul_left 2 (hpow_le.trans hL_le)).trans (Nat.mul_div_le (nthPrimeModEq q a N) 2)
      simpa [X] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hlog_nonneg : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (2 * X) ≤ Real.log (2 * (nthPrimeModEq q a N : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hpow_le : (Real.log (2 * X)) ^ 2 ≤ (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 2 := by
      gcongr
    exact hsh.trans (mul_le_mul_of_nonneg_left hpow_le hC₀_nn)
  have hsum_le :
      (∑ j ∈ Finset.range (L + 1), ((shell j).card : ℝ)) ≤
        ((L + 1 : ℕ) : ℝ) * (C₀ * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 2) := by
    calc
      (∑ j ∈ Finset.range (L + 1), ((shell j).card : ℝ))
        ≤ ∑ _j ∈ Finset.range (L + 1), C₀ * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 2 :=
          Finset.sum_le_sum hshell_bound
      _ = ((L + 1 : ℕ) : ℝ) * (C₀ * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hL_bound :
      ((L + 1 : ℕ) : ℝ) ≤ Real.log (2 * (nthPrimeModEq q a N : ℝ)) / Real.log 2 := by
    have h2L : 2 ^ L ≤ nthPrimeModEq q a N :=
      (Nat.pow_log_le_self 2 hqN_ne).trans (Nat.div_le_self (nthPrimeModEq q a N) 2)
    have h2L1_nat : 2 ^ (L + 1) ≤ 2 * nthPrimeModEq q a N := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 h2L
    have h2L1_real : (2 : ℝ) ^ (L + 1) ≤ 2 * (nthPrimeModEq q a N : ℝ) := by
      exact_mod_cast h2L1_nat
    have hlog_mul :
        ((L + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (2 * (nthPrimeModEq q a N : ℝ)) :=
      Real.le_log_of_pow_le (by norm_num) h2L1_real
    exact (le_div_iff₀ hlog2_pos).mpr hlog_mul
  have hcoef_nonneg : 0 ≤ C₀ * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 2 := by
    positivity
  calc
    ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (Finset.range N)).card : ℝ)
      ≤ ((L + 1 : ℕ) : ℝ) * (C₀ * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 2) :=
        hcard_le.trans hsum_le
    _ ≤ (Real.log (2 * (nthPrimeModEq q a N : ℝ)) / Real.log 2) *
          (C₀ * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 2) :=
        mul_le_mul_of_nonneg_right hL_bound hcoef_nonneg
    _ = (C₀ / Real.log 2) * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 3 := by ring

end Andrica
