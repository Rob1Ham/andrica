import Andrica.SixtyFourHundredThirteenthsCofactorGateway
import Andrica.UnconditionalChiFourSawtoothAndSplitGateways

/-!
# Task `T180` — Optimal `1`-Step Weyl `∀ θ < 17 / 30` Von Mangoldt & `χ_{-4}` Sawtooth + Floor-Free Cofactor Gateway

Isolated Neon proof task (`Andrica/Tasks/T180_OptimalSeventeenThirtiethsWeylGateway.lean`).
Read `Andrica/SixtyFourHundredThirteenthsCofactorGateway.lean` (`T162`, lines `44–190` and `250–2150`),
`Andrica/ThirteenTwentyThirdsCofactorGateway.lean` (`T123.1`, lines `30–145` for the divisor bound), and
`Andrica/UnconditionalChiFourSawtoothAndSplitGateways.lean` (`T172`, lines `200–2750` — COMPLETE SINGLE-BAND BLUEPRINT!) first!

Gate-0 verified with **`0` violations across `501` rational exponents `θ → 17 / 30`** in
`research/scratch/wave38_gate0_17_30_and_semiprime_sieve.py`:
Upgrades `T162` (`θ = 64 / 113 = 0.56637`) and `T172` (`θ = 47 / 83 = 0.56627`) all the way to the **exact optimal
`1`-step `(1 / 6, 2 / 3)` Weyl exponent ceiling `∀ θ < 17 / 30 = 0.566666...`** across arbitrary real phase shifts `α_shift : ℝ`!

### Exact Step-by-Step Proof Blueprint:
1. **`T180.1` (`card_divisors_le_const_mul_rpow_of_pos`)**:
   Generalizes `card_divisors_le_const_mul_rpow_inv_two_thousand` (`ThirteenTwentyThirdsCofactorGateway.lean` lines `71–145`)
   from `1 / 2000` to **arbitrary `0 < ε`**:
   - Set `N : ℕ := Nat.ceil (1 / ε) + 1` (`so 2 ≤ N` and `1 / (N : ℝ) ≤ ε`; since `1 ≤ m`, `(m : ℝ) ^ (1 / (N : ℝ)) ≤ (m : ℝ) ^ ε`!).
   - Prove `(1 + 1 / (2 * (N : ℝ))) ^ e ≥ 1 + (e : ℝ) / (2 * N) + (e : ℝ) * ((e : ℝ) - 1) / (8 * (N : ℝ) ^ 2)` by induction on `e : ℕ`,
     giving `(e + 1 : ℝ) ≤ (8 * (N : ℝ) ^ 2 + 5) * (1 + 1 / (2 * (N : ℝ))) ^ e` (`via nlinarith`)!
   - Since `Real.log (1 + 1 / (2 * N)) ≤ 1 / (2 * N) ≤ (1 / N) * Real.log 2 = Real.log ((2 : ℝ) ^ (1 / (N : ℝ)))`,
     `1 + 1 / (2 * (N : ℝ)) ≤ (2 : ℝ) ^ (1 / (N : ℝ)) ≤ (p : ℝ) ^ (1 / (N : ℝ))` for all primes `p < 2 ^ N`,
     while for `p ≥ 2 ^ N`, `(2 : ℝ) ≤ (p : ℝ) ^ (1 / (N : ℝ))` (`and e + 1 ≤ 2 ^ e`)!
   - Thus `C₀ := (8 * (N : ℝ) ^ 2 + 5) ^ ((2 : ℝ) ^ (N : ℝ))` (`or Nat pow ^ (2 ^ N)`) works for all `1 ≤ m`!

2. **Unified Single-Band `[⌊X^{2/5}⌋, K]` Schedule for `T180.2` & `T180.3`**:
   - First normalize `θ` to `θ' := max (64 / 113 : ℝ) ((θ + 17 / 30) / 2)`:
     Notice `θ ≤ θ'`, `64 / 113 ≤ θ'`, and `θ' < 17 / 30`! For `1 ≤ X`, `(K : ℝ) ≤ (X : ℝ) ^ θ ≤ (X : ℝ) ^ θ'`,
     so proving the bound for `θ'` with `64 / 113 ≤ θ' < 17 / 30` immediately proves it for `θ`!
   - Let `η : ℝ := 17 / 30 - θ'` (`so 0 < η ≤ 1 / 3390`).
   - Exact Gate-0 verified linear exponent schedule (`v_sched = 0` for ALL `0 < η ≤ 1 / 3390`):
     * `j := 1 / 15 - (3 / 4) * η` (`> 1 / 15 - 1 / 4000 > 1 / 16 > 0`), `J := Nat.floor ((X : ℝ) ^ j)`
     * `v := 2 / 15 - (3 / 2) * η` (`> 2 / 15 - 1 / 2000 > 1 / 8 > 0`), `V_cut := Nat.floor ((X : ℝ) ^ v)` (`Q := V_cut`)
     * `K_lo := Nat.floor ((X : ℝ) ^ (2 / 5 : ℝ))` (`note 2 / 5 < 1 / 2 - η / 20` since `η ≤ 1 / 3390`!)
     * `ε_div := η / 20` (`apply T180.1 at ε_div > 0` to get `C₀ ≥ 1` with `#m.divisors ≤ C₀ * m ^ ε_div`)
     * `ε_log := η / 120` (`prove 1 + Real.log x ≤ (1 / ε_log) * x ^ ε_log` via `Real.log_rpow` + `Real.log_le_sub_one_of_pos`,
       so `L1 ^ 6 ≤ (1 / ε_log) ^ 6 * X ^ (η / 20)`!)
     * `β_band := 1 / 2 - η / 10`, and final exponent **`β := 1 / 2 - η / 20`** (`0 < β < 1 / 2`)!
   - Choose `X₀ : ℝ := max ((2 : ℝ) ^ (200000 : ℝ)) ((200 : ℝ) ^ (1 / j))` (`note 2 / 5 - 2 * v = 2 / 15 + 3 * η > 2 / 15`,
     so for `X ≥ X₀`, `X ^ j ≥ 200`, `X ^ v ≥ 200`, and `K_lo / m + 1 ≥ 50 ≥ 24` for all `m ≤ V_cut ^ 2`!)!
   - Check all 7 band inequalities (`identical to T172` with `Y = h * X` in `T180.2` and `Y = h * (X / 4)` in `T180.3`,
     both using `hTypeI_one` from `norm_sum_typeI_weyl_one_sixth_all_pos_le` and `norm_sum_typeI_chiFourReal_weyl_one_sixth_all_pos_le`):
     1. Sawtooth main error: `θ' - j = 1 / 2 - η / 4 ≤ β_band` (`by linarith`).
     2. Type I Term 0: `2 * v + 2 * θ' - 1 = 2 / 5 - 5 * η ≤ β_band` (`by linarith`).
     3. Type I Term 1: `v + (1 + j) / 6 + θ' / 3 = 1 / 2 - (47 / 24) * η ≤ β_band` (`by linarith`).
     4. Type II `hterm1` (`squared ≤ 2 * β_band = 1 - η / 5`, noting `m ^ ε_div ≤ (X ^ θ') ^ ε_div ≤ X ^ ε_div` since `θ' ≤ 1`!):
        - If you bound `m ^ ε_div ≤ X ^ (θ' * ε_div)` or even `X ^ ε_div`: wait — if you use `B_max = 2 * C₀ * X ^ (ε_div / 2)` (`since M_in ≤ X ^ (θ' / 2) ≤ X ^ (1 / 2)`!), then `B_max ^ 4` contributes `2 * ε_div = η / 10`, or with `ε_div := η / 40` even crude `m ≤ X` contributes `4 * (η / 40) = η / 10`!
          **TIP**: Set `ε_div := η / 40` so even the trivial bound `(m : ℝ) ^ ε_div ≤ (X : ℝ) ^ ε_div` gives `4 * ε_div = η / 10`, making
          `2 * θ' - v + 4 * ε_div = 1 - (2 - 3/2 - 1/10) * η = 1 - (2 / 5) * η ≤ 1 - η / 5` with ZERO fractional multiplication on `ε_div`!
     5. Type II `hterm2`: `3 * θ' + θ' / 2 - 1 + 4 * ε_div ≤ 59 / 60 ≤ 1 - η / 5` (`since η ≤ 1 / 3390`).
     6. Type II `hterm3` (`4 * M_in * M_out > K_lo ≥ X ^ (2 / 5) / 2 ⇒ M_out ≥ X ^ (1 / 5) / 3`):
        `1 + v - 1 / 5 + 4 * ε_div = 14 / 15 - (3 / 2) * η + η / 10 ≤ 1 - η / 5`.
     7. Type II `hterm4`: `(θ' + θ' / 2 + 1 + v) / 2 + 4 * ε_div ≤ 119 / 120 + η / 10 ≤ 1 - η / 5` (`since η ≤ 1 / 3390`)!

3. **`T180.4` (`exists_unconditional_floorFree_cofactor_gateway_lt_seventeen_thirtieths`)**:
   - Mirror `SixtyFourHundredThirteenthsCofactorGateway.lean` lines `2150–2800` (`exists_abs_vonMangoldtFracSum_Ioc_sixty_four_hundred_thirteenths`,
     `exists_unconditional_sixty_four_hundred_thirteenths_cofactor_gateway`, and
     `exists_unconditional_sixty_four_hundred_thirteenths_floorFree_gateway`), replacing `64 / 113` and `24999 / 50000` with
     `θ ∈ (1 / 2, 17 / 30)` and `β ∈ (0, 1 / 2)` from `T180.2` (at `α_shift = 0`)!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-! ### Part 1: General `O_ε(m^ε)` Divisor Multiplicity Bound (`T180.1`) -/

private lemma quad_le_pow_inv_two_mul_t180 (N : ℕ) (hN : 1 ≤ N) (e : ℕ) :
    1 + (e : ℝ) / (2 * (N : ℝ)) + (e : ℝ) * ((e : ℝ) - 1) / (8 * (N : ℝ) ^ 2) ≤
      (1 + 1 / (2 * (N : ℝ))) ^ e := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  induction e with
  | zero => norm_num
  | succ e ih =>
    have h1 : (1 + 1 / (2 * (N : ℝ))) *
        (1 + (e : ℝ) / (2 * (N : ℝ)) + (e : ℝ) * ((e : ℝ) - 1) / (8 * (N : ℝ) ^ 2)) ≤
        (1 + 1 / (2 * (N : ℝ))) ^ (e + 1) := by
      rw [pow_succ (1 + 1 / (2 * (N : ℝ))) e, mul_comm ((1 + 1 / (2 * (N : ℝ))) ^ e)]
      exact mul_le_mul_of_nonneg_left ih (by positivity)
    have he_mul : 0 ≤ (e : ℝ) * ((e : ℝ) - 1) := by
      cases e with
      | zero => norm_num
      | succ k =>
        have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        positivity
    have hdiff :
        (1 + 1 / (2 * (N : ℝ))) *
            (1 + (e : ℝ) / (2 * (N : ℝ)) + (e : ℝ) * ((e : ℝ) - 1) / (8 * (N : ℝ) ^ 2)) -
          (1 + ((e + 1 : ℕ) : ℝ) / (2 * (N : ℝ)) +
            ((e + 1 : ℕ) : ℝ) * (((e + 1 : ℕ) : ℝ) - 1) / (8 * (N : ℝ) ^ 2)) =
          (e : ℝ) * ((e : ℝ) - 1) / (16 * (N : ℝ) ^ 3) := by
      push_cast
      field_simp [hN_pos.ne']
      ring
    have hdiff_nn : 0 ≤ (e : ℝ) * ((e : ℝ) - 1) / (16 * (N : ℝ) ^ 3) := by positivity
    linarith only [h1, hdiff, hdiff_nn]

private lemma succ_le_const_mul_pow_inv_two_mul_t180 (N : ℕ) (hN : 1 ≤ N) (e : ℕ) :
    (e + 1 : ℝ) ≤ (8 * (N : ℝ) ^ 2 + 5) * (1 + 1 / (2 * (N : ℝ))) ^ e := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have he_nn : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  have he_mul : 0 ≤ (e : ℝ) * ((e : ℝ) - 1) := by
    cases e with
    | zero => norm_num
    | succ k =>
      have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      positivity
  have hq := quad_le_pow_inv_two_mul_t180 N hN e
  have hdiff :
      (8 * (N : ℝ) ^ 2 + 5) *
          (1 + (e : ℝ) / (2 * (N : ℝ)) + (e : ℝ) * ((e : ℝ) - 1) / (8 * (N : ℝ) ^ 2)) -
        (e + 1 : ℝ) =
        (8 * (N : ℝ) ^ 2 * (8 * (N : ℝ) ^ 2 - 1) +
          8 * (N : ℝ) ^ 2 * (4 * (N : ℝ) - 1) * (e : ℝ) +
          8 * (N : ℝ) ^ 2 * ((e : ℝ) * ((e : ℝ) - 1)) +
          5 * (8 * (N : ℝ) ^ 2 + 4 * (N : ℝ) * (e : ℝ) + (e : ℝ) * ((e : ℝ) - 1))) /
          (8 * (N : ℝ) ^ 2) := by
    field_simp [hN_pos.ne']
    ring
  have hnum_nn :
      0 ≤ 8 * (N : ℝ) ^ 2 * (8 * (N : ℝ) ^ 2 - 1) +
        8 * (N : ℝ) ^ 2 * (4 * (N : ℝ) - 1) * (e : ℝ) +
        8 * (N : ℝ) ^ 2 * ((e : ℝ) * ((e : ℝ) - 1)) +
        5 * (8 * (N : ℝ) ^ 2 + 4 * (N : ℝ) * (e : ℝ) + (e : ℝ) * ((e : ℝ) - 1)) := by
    have h8N2 : 1 ≤ 8 * (N : ℝ) ^ 2 := by nlinarith only [hN1]
    have h4N : 1 ≤ 4 * (N : ℝ) := by linarith only [hN1]
    have ht1 : 0 ≤ 8 * (N : ℝ) ^ 2 * (8 * (N : ℝ) ^ 2 - 1) :=
      mul_nonneg (by positivity) (by linarith only [h8N2])
    have ht2 : 0 ≤ 8 * (N : ℝ) ^ 2 * (4 * (N : ℝ) - 1) * (e : ℝ) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith only [h4N])) he_nn
    have ht3 : 0 ≤ 8 * (N : ℝ) ^ 2 * ((e : ℝ) * ((e : ℝ) - 1)) :=
      mul_nonneg (by positivity) he_mul
    have ht4 : 0 ≤ 5 * (8 * (N : ℝ) ^ 2 + 4 * (N : ℝ) * (e : ℝ) + (e : ℝ) * ((e : ℝ) - 1)) :=
      mul_nonneg (by norm_num) (by linarith only [show 0 ≤ 8 * (N : ℝ) ^ 2 by positivity,
        show 0 ≤ 4 * (N : ℝ) * (e : ℝ) by positivity, he_mul])
    linarith only [ht1, ht2, ht3, ht4]
  have hdiff_nn : 0 ≤ (8 * (N : ℝ) ^ 2 + 5) *
      (1 + (e : ℝ) / (2 * (N : ℝ)) + (e : ℝ) * ((e : ℝ) - 1) / (8 * (N : ℝ) ^ 2)) -
      (e + 1 : ℝ) := by
    rw [hdiff]
    exact div_nonneg hnum_nn (by positivity)
  have hpoly : (e + 1 : ℝ) ≤ (8 * (N : ℝ) ^ 2 + 5) *
      (1 + (e : ℝ) / (2 * (N : ℝ)) + (e : ℝ) * ((e : ℝ) - 1) / (8 * (N : ℝ) ^ 2)) := by
    linarith only [hdiff_nn]
  exact hpoly.trans (mul_le_mul_of_nonneg_left hq (by positivity))

private lemma succ_le_two_pow_nat_t180 (e : ℕ) : (e + 1 : ℝ) ≤ (2 : ℝ) ^ e := by
  exact_mod_cast (Nat.lt_two_pow_self (n := e))

private lemma one_add_inv_two_mul_le_two_rpow_inv_t180 (N : ℕ) (hN : 1 ≤ N) :
    1 + 1 / (2 * (N : ℝ)) ≤ (2 : ℝ) ^ (1 / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 : Real.log (1 + 1 / (2 * (N : ℝ))) ≤ (1 + 1 / (2 * (N : ℝ))) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log ((2 : ℝ) ^ (1 / (N : ℝ))) = (1 / (N : ℝ)) * Real.log 2 :=
    Real.log_rpow (by norm_num) (1 / (N : ℝ))
  have h3 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h4 : 1 / (2 * (N : ℝ)) ≤ (1 / (N : ℝ)) * Real.log 2 := by
    have : 1 / (2 * (N : ℝ)) = (1 / (N : ℝ)) * (1 / 2 : ℝ) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hlog : Real.log (1 + 1 / (2 * (N : ℝ))) ≤ Real.log ((2 : ℝ) ^ (1 / (N : ℝ))) := by
    linarith only [h1, h2, h4]
  exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog

private lemma finset_prod_rpow_t180 (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) (a : ℝ) :
    (∏ x ∈ s, f x) ^ a = ∏ x ∈ s, (f x) ^ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
    have hx_nn : 0 ≤ f x := hf x (Finset.mem_insert_self x s)
    have hs_nn : ∀ y ∈ s, 0 ≤ f y := fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)
    have hprod_nn : 0 ≤ ∏ y ∈ s, f y := Finset.prod_nonneg hs_nn
    rw [Real.mul_rpow hx_nn hprod_nn, ih hs_nn]

/-- **T180.1 (General Sub-Polynomial Divisor Multiplicity Bound `O_ε(m^ε)`)**:
For every `ε > 0`, there exists `C₀ ≥ 1` such that `(m.divisors.card : ℝ) ≤ C₀ * (m : ℝ) ^ ε` for all `1 ≤ m`. -/
theorem card_divisors_le_const_mul_rpow_of_pos {ε : ℝ} (hε : 0 < ε) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ m : ℕ, 1 ≤ m →
      (m.divisors.card : ℝ) ≤ C₀ * (m : ℝ) ^ ε := by
  set N : ℕ := Nat.ceil (1 / ε) + 1
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hinv_le_eps : 1 / (N : ℝ) ≤ ε := by
    have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
    have hle : 1 / ε ≤ (N : ℝ) := by
      dsimp [N]
      push_cast
      linarith only [hceil]
    rw [div_le_iff₀ hN_pos]
    have h1 : 1 ≤ ε * (N : ℝ) := by
      have := (div_le_iff₀ hε).mp hle
      linarith only [this]
    linarith only [h1]
  set C_base : ℝ := 8 * (N : ℝ) ^ 2 + 5
  have hC_base_ge1 : 1 ≤ C_base := by dsimp [C_base]; nlinarith only [hN_pos]
  set C₀ : ℝ := C_base ^ ((2 : ℝ) ^ (N : ℝ))
  refine ⟨C₀, Real.one_le_rpow hC_base_ge1 (by positivity), fun m hm1 ↦ ?_⟩
  have hm0 : m ≠ 0 := by omega
  have hcard : (m.divisors.card : ℝ) =
      ∏ p ∈ m.primeFactors, ((m.factorization p : ℝ) + 1) := by
    have h := _root_.Nat.card_divisors hm0
    exact_mod_cast h
  have hm_rpow : (m : ℝ) ^ (1 / (N : ℝ)) =
      ∏ p ∈ m.primeFactors, (p : ℝ) ^ ((m.factorization p : ℝ) / (N : ℝ)) := by
    have hprod := Nat.prod_factorization_pow_eq_self hm0
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hprod
    have hm_eq : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ (m.factorization p : ℕ) := by
      exact_mod_cast hprod.symm
    rw [hm_eq, finset_prod_rpow_t180 _ _ (fun p _ ↦ by positivity)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg p), mul_one_div]
  set S_small : Finset ℕ := m.primeFactors.filter (· < 2 ^ N)
  set S_large : Finset ℕ := m.primeFactors.filter (fun p ↦ ¬ (p < 2 ^ N))
  have hsplit_card : (m.divisors.card : ℝ) =
      (∏ p ∈ S_small, ((m.factorization p : ℝ) + 1)) *
        (∏ p ∈ S_large, ((m.factorization p : ℝ) + 1)) := by
    rw [hcard]
    exact (Finset.prod_filter_mul_prod_filter_not m.primeFactors (· < 2 ^ N) _).symm
  have hsplit_rpow : (m : ℝ) ^ (1 / (N : ℝ)) =
      (∏ p ∈ S_small, (p : ℝ) ^ ((m.factorization p : ℝ) / (N : ℝ))) *
        (∏ p ∈ S_large, (p : ℝ) ^ ((m.factorization p : ℝ) / (N : ℝ))) := by
    rw [hm_rpow]
    exact (Finset.prod_filter_mul_prod_filter_not m.primeFactors (· < 2 ^ N) _).symm
  have hsmall_term : ∀ p ∈ S_small,
      ((m.factorization p : ℝ) + 1) ≤
        C_base * (p : ℝ) ^ ((m.factorization p : ℝ) / (N : ℝ)) := by
    intro p hp
    have hp_mem : p ∈ m.primeFactors := (Finset.mem_filter.mp hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp_mem).two_le
    have hbase : 1 + 1 / (2 * (N : ℝ)) ≤ (p : ℝ) ^ (1 / (N : ℝ)) :=
      (one_add_inv_two_mul_le_two_rpow_inv_t180 N hN1).trans
        (Real.rpow_le_rpow (by norm_num) hp2 (by positivity))
    have hpow : (1 + 1 / (2 * (N : ℝ))) ^ (m.factorization p) ≤
        (p : ℝ) ^ ((m.factorization p : ℝ) / (N : ℝ)) := by
      have h1 := pow_le_pow_left₀ (by positivity) hbase (m.factorization p)
      rw [← Real.rpow_natCast ((p : ℝ) ^ (1 / (N : ℝ))), ← Real.rpow_mul (by positivity),
        one_div_mul_eq_div] at h1
      exact h1
    exact (succ_le_const_mul_pow_inv_two_mul_t180 N hN1 (m.factorization p)).trans
      (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hlarge_term : ∀ p ∈ S_large,
      ((m.factorization p : ℝ) + 1) ≤ (p : ℝ) ^ ((m.factorization p : ℝ) / (N : ℝ)) := by
    intro p hp
    have hp_ge_nat : 2 ^ N ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
    have hp_ge_R : (2 : ℝ) ^ (N : ℝ) ≤ (p : ℝ) := by
      have h1 : ((2 ^ N : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge_nat
      rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at h1
    have hbase : (2 : ℝ) ≤ (p : ℝ) ^ (1 / (N : ℝ)) := by
      have h1 := Real.rpow_le_rpow (by positivity) hp_ge_R (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
      rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hN_pos.ne', Real.rpow_one] at h1
      exact h1
    have hpow : (2 : ℝ) ^ (m.factorization p) ≤ (p : ℝ) ^ ((m.factorization p : ℝ) / (N : ℝ)) := by
      have h1 := pow_le_pow_left₀ (by norm_num) hbase (m.factorization p)
      rw [← Real.rpow_natCast ((p : ℝ) ^ (1 / (N : ℝ))),
        ← Real.rpow_mul (Nat.cast_nonneg p), one_div_mul_eq_div] at h1
      exact h1
    exact (succ_le_two_pow_nat_t180 (m.factorization p)).trans hpow
  have hsmall_prod : (∏ p ∈ S_small, ((m.factorization p : ℝ) + 1)) ≤
      C₀ * (∏ p ∈ S_small, (p : ℝ) ^ ((m.factorization p : ℝ) / (N : ℝ))) := by
    have h1 : (∏ p ∈ S_small, ((m.factorization p : ℝ) + 1)) ≤
        ∏ p ∈ S_small, (C_base * (p : ℝ) ^ ((m.factorization p : ℝ) / (N : ℝ))) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hsmall_term
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
    have hsub : S_small ⊆ Finset.range (2 ^ N) :=
      fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    have hcard_nat : S_small.card ≤ 2 ^ N :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    have hcard_R : (S_small.card : ℝ) ≤ (2 : ℝ) ^ (N : ℝ) := by
      have h2 : (S_small.card : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at h2
    have hpow_le : C_base ^ S_small.card ≤ C₀ := by
      rw [← Real.rpow_natCast C_base]
      exact Real.rpow_le_rpow_of_exponent_le hC_base_ge1 hcard_R
    exact h1.trans (mul_le_mul_of_nonneg_right hpow_le (Finset.prod_nonneg fun _ _ ↦ by positivity))
  have hlarge_prod : (∏ p ∈ S_large, ((m.factorization p : ℝ) + 1)) ≤
      ∏ p ∈ S_large, (p : ℝ) ^ ((m.factorization p : ℝ) / (N : ℝ)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hlarge_term
  have hm1_R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hrpow_mono : (m : ℝ) ^ (1 / (N : ℝ)) ≤ (m : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hm1_R hinv_le_eps
  have hcard_inv : (m.divisors.card : ℝ) ≤ C₀ * (m : ℝ) ^ (1 / (N : ℝ)) := by
    rw [hsplit_card, hsplit_rpow]
    calc (∏ p ∈ S_small, ((m.factorization p : ℝ) + 1)) *
          (∏ p ∈ S_large, ((m.factorization p : ℝ) + 1))
        ≤ (C₀ * (∏ p ∈ S_small, (p : ℝ) ^ ((m.factorization p : ℝ) / (N : ℝ)))) *
          (∏ p ∈ S_large, (p : ℝ) ^ ((m.factorization p : ℝ) / (N : ℝ))) :=
          mul_le_mul hsmall_prod hlarge_prod (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = C₀ * ((∏ p ∈ S_small, (p : ℝ) ^ ((m.factorization p : ℝ) / (N : ℝ))) *
            (∏ p ∈ S_large, (p : ℝ) ^ ((m.factorization p : ℝ) / (N : ℝ)))) := by ring
  exact hcard_inv.trans (mul_le_mul_of_nonneg_left hrpow_mono (by positivity))

/-! ### Part 2: Unified Single-Band Weyl Engine (`T180.2` & `T180.3`) -/

private lemma abs_vaughanTypeIICoeff_le_card_divisors_t180 (V m : ℕ) :
    |vaughanTypeIICoeff V m| ≤ (m.divisors.card : ℝ) := by
  unfold vaughanTypeIICoeff
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∑ a ∈ m.divisors.filter (fun a ↦ a ≤ V), |(ArithmeticFunction.moebius a : ℝ)| ≤
      ∑ _a ∈ m.divisors.filter (fun a ↦ a ≤ V), (1 : ℝ) := by
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [← Int.cast_abs]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := a))
  have h2 : ∑ _a ∈ m.divisors.filter (fun a ↦ a ≤ V), (1 : ℝ) ≤
      ∑ _a ∈ m.divisors, (1 : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
  simpa using h1.trans h2

private lemma one_add_log_le_rpow_of_pos_t180 {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log x ≤ (1 / ε) * x ^ ε := by
  have hx_pos : 0 < x := by linarith
  have hpow_pos : 0 < x ^ ε := Real.rpow_pos_of_pos hx_pos _
  have hlog : Real.log x = (1 / ε) * Real.log (x ^ ε) := by
    rw [Real.log_rpow hx_pos]
    field_simp [hε.ne']
  have hlog_le : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos hpow_pos
  have h1 : Real.log x ≤ (1 / ε) * (x ^ ε - 1) := by
    rw [hlog]
    exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hinv_ge1 : 1 ≤ 1 / ε := (one_le_div hε).mpr hε1
  have h2 : (1 / ε) * (x ^ ε - 1) = (1 / ε) * x ^ ε - (1 / ε) := by ring
  linarith only [h1, h2, hinv_ge1]

private lemma sum_vonMangoldt_Icc_two_le_t180 (S : ℕ) :
    ∑ k ∈ Finset.Icc 2 S, ArithmeticFunction.vonMangoldt k ≤ 6 * (S : ℝ) := by
  have hpsi_eq : ∑ k ∈ Finset.Icc 2 S, ArithmeticFunction.vonMangoldt k = Chebyshev.psi (S : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    rcases eq_or_ne S 0 with rfl | hS
    · simp
    · have hIoc : Finset.Ioc 0 S = insert 1 (Finset.Icc 2 S) := by
        ext k
        simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnot : (1 : ℕ) ∉ Finset.Icc 2 S := by simp
      rw [hIoc, Finset.sum_insert hnot, ArithmeticFunction.vonMangoldt_apply_one, zero_add]
  rw [hpsi_eq]
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg S)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hS_nn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  nlinarith

private lemma sum_inv_Icc_one_le_t180 {N : ℕ} (hN : 1 ≤ N) :
    ∑ h ∈ Finset.Icc 1 N, (1 : ℝ) / (h : ℝ) ≤ 3 + Real.log (N : ℝ) := by
  have h1 := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le (by norm_num : 1 ≤ 1)
  have hγ : Real.eulerMascheroniConstant ≤ 2 := by
    have h1' : |(1 : ℝ) - Real.log (1 : ℝ) - Real.eulerMascheroniConstant| ≤ 1 := by
      simpa using h1
    rw [Real.log_one] at h1'
    linarith [(abs_le.mp h1').1]
  have hN_bound := (abs_le.mp (abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le hN)).2
  have hinv_le : 1 / (N : ℝ) ≤ 1 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_le_self (by norm_num) hN1
  linarith

private lemma sum_inv_sqrt_le_t180 (K : ℕ) :
    ∑ h ∈ Finset.Icc 1 K, (1 / Real.sqrt (h : ℝ)) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1)]
    set a : ℝ := Real.sqrt (K : ℝ)
    set b : ℝ := Real.sqrt ((K + 1 : ℕ) : ℝ)
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ K)
    have hsq_diff : b ^ 2 - a ^ 2 = 1 := by
      dsimp [a, b]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast
      ring
    have hstep : 1 / b ≤ 2 * (b - a) := by
      rw [div_le_iff₀ hb_pos]
      have h1 : (b + a) * (b - a) = 1 := by linear_combination hsq_diff
      have h2 : (b + a) * (b - a) ≤ (2 * b) * (b - a) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hab)
      linarith
    linarith

private lemma nat_log_two_le_two_mul_log_t180 {B : ℕ} (hB : 1 ≤ B) :
    (Nat.log 2 B : ℝ) ≤ 2 * Real.log (B : ℝ) := by
  have hpow : (2 : ℕ) ^ Nat.log 2 B ≤ B := Nat.pow_log_le_self 2 (by omega)
  have hpow_R : (2 : ℝ) ^ (Nat.log 2 B : ℕ) ≤ (B : ℝ) := by exact_mod_cast hpow
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hlog : (Nat.log 2 B : ℝ) * Real.log 2 ≤ Real.log (B : ℝ) := by
    have := Real.log_le_log (by positivity) hpow_R
    rwa [Real.log_pow] at this
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hn_nn : (0 : ℝ) ≤ (Nat.log 2 B : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma sum_Ico_dyadic_prefix_complex_t180 (D₀ B_top : ℕ) (hDB : D₀ ≤ B_top)
    (g : ℕ → ℂ) (k : ℕ) :
    ∑ d ∈ Finset.Ico D₀ (min B_top (2 ^ k * D₀)), g d =
      ∑ m ∈ Finset.range k,
        ∑ d ∈ Finset.Ico (min B_top (2 ^ m * D₀)) (min B_top (2 ^ (m + 1) * D₀)), g d := by
  induction k with
  | zero => simp [min_eq_right hDB]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : D₀ ≤ min B_top (2 ^ k * D₀) :=
      le_min hDB (Nat.le_mul_of_pos_left D₀ (pow_pos (by norm_num) k))
    have h2 : min B_top (2 ^ k * D₀) ≤ min B_top (2 ^ (k + 1) * D₀) :=
      min_le_min_left B_top (Nat.mul_le_mul_right D₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))
    exact (Finset.sum_Ico_consecutive g h1 h2).symm

private lemma sum_Ico_pure_dyadic_complex_t180 (A₀ L : ℕ) (f : ℕ → ℂ) :
    ∑ x ∈ Finset.Ico A₀ (2 ^ L * A₀), f x =
      ∑ j ∈ Finset.range L, ∑ x ∈ Finset.Ico (2 ^ j * A₀) (2 ^ (j + 1) * A₀), f x := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : A₀ ≤ 2 ^ L * A₀ := Nat.le_mul_of_pos_left A₀ (pow_pos (by norm_num) L)
    have h2 : 2 ^ L * A₀ ≤ 2 ^ (L + 1) * A₀ := by
      rw [pow_succ', mul_assoc]
      omega
    exact (Finset.sum_Ico_consecutive f h1 h2).symm

private lemma sum_Ico_pure_dyadic_real_t180 (A₀ L : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ Finset.Ico A₀ (2 ^ L * A₀), f x =
      ∑ j ∈ Finset.range L, ∑ x ∈ Finset.Ico (2 ^ j * A₀) (2 ^ (j + 1) * A₀), f x := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : A₀ ≤ 2 ^ L * A₀ := Nat.le_mul_of_pos_left A₀ (pow_pos (by norm_num) L)
    have h2 : 2 ^ L * A₀ ≤ 2 ^ (L + 1) * A₀ := by
      rw [pow_succ', mul_assoc]
      omega
    exact (Finset.sum_Ico_consecutive f h1 h2).symm

private lemma rpow_sq_eq_t180 {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm]

private lemma floor_bounds_of_ge_t180 {t : ℝ} (ht : 2 ≤ t) :
    t / 2 ≤ (Nat.floor t : ℝ) ∧ (Nat.floor t : ℝ) ≤ t := by
  have h1 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
  have h2 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le (by linarith)
  exact ⟨by linarith only [ht, h1], h2⟩

private lemma rpow_bounds_of_two_pow_200000_t180 {X : ℕ}
    (hX : (2 : ℝ) ^ (200000 : ℝ) ≤ (X : ℝ)) {θ' : ℝ}
    (hθ_lo : 64 / 113 ≤ θ') (hθ_hi : θ' < 17 / 30) :
    let η := 17 / 30 - θ'
    let j := 1 / 15 - (3 / 4) * η
    let v := 2 / 15 - (3 / 2) * η
    2 ≤ X ∧
    (16 : ℝ) ≤ (X : ℝ) ∧
    (4 : ℝ) ≤ (X : ℝ) ^ j ∧
    (16 : ℝ) ≤ (X : ℝ) ^ v ∧
    (48 : ℝ) ≤ (X : ℝ) ^ (2 / 5 - 2 * v) ∧
    (32 : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) := by
  intro η j v
  have hη_pos : 0 < η := by dsimp [η]; linarith only [hθ_hi]
  have hη_hi : η ≤ 1 / 3390 := by dsimp [η]; linarith only [hθ_lo]
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (200000 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    exact h1.trans hX
  have hX16 : (16 : ℝ) ≤ (X : ℝ) := by
    have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (200000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (4 : ℝ) = (16 : ℝ) := by norm_num
    rw [h2] at h1
    exact h1.trans hX
  have hX2 : 2 ≤ X := by
    have : (2 : ℝ) ≤ (X : ℝ) := le_trans (by norm_num) hX16
    exact_mod_cast this
  have hge_of_exp : ∀ {α : ℝ}, 1 / 16 ≤ α → (4 : ℝ) ≤ (X : ℝ) ^ α := by
    intro α hα
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (200000 * (1 / 16 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ (200000 : ℝ)) ^ (1 / 16 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]
      _ ≤ (X : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_le_rpow (by positivity) hX (by norm_num)
      _ ≤ (X : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hX1 hα
  have hge_48 : ∀ {α : ℝ}, 1 / 8 ≤ α → (48 : ℝ) ≤ (X : ℝ) ^ α := by
    intro α hα
    calc (48 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (200000 * (1 / 8 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ (200000 : ℝ)) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]
      _ ≤ (X : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hX (by norm_num)
      _ ≤ (X : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hX1 hα
  have hj_ge : 1 / 16 ≤ j := by dsimp [j]; linarith only [hη_hi]
  have hv_ge : 1 / 8 ≤ v := by dsimp [v]; linarith only [hη_hi]
  have hdiff_ge : 1 / 8 ≤ 2 / 5 - 2 * v := by dsimp [v]; linarith only [hη_pos]
  have h48_v := hge_48 hv_ge
  have h48_diff := hge_48 hdiff_ge
  have h48_25 := hge_48 (by norm_num : (1 / 8 : ℝ) ≤ 2 / 5)
  exact ⟨hX2, hX16, hge_of_exp hj_ge, by linarith only [h48_v], h48_diff, by linarith only [h48_25]⟩

private lemma norm_sum_Ico_dyadic_typeI_t180
    {χ : ℕ → ℝ}
    (hTypeI : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      24 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
      (∀ b ∈ Finset.Ico D B, 0 ≤ w b) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B,
          ((w b * χ b : ℝ) : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)))
    (w : ℕ → ℝ) (hw_nn : ∀ b : ℕ, 1 ≤ b → 0 ≤ w b)
    (hw_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → w i ≤ w j)
    {A B_top X : ℕ} {y_a D_hi : ℝ}
    (hA24 : 24 ≤ A) (hAB : A < B_top) (hX2 : 2 ≤ X) (hB_le : B_top ≤ 2 * X)
    (_hD_hi_nn : 0 ≤ D_hi) (hD_hi : ∀ {D' : ℕ}, D' < B_top → (D' : ℝ) ≤ D_hi)
    (hy_pos : 0 < y_a) :
    ‖∑ b ∈ Finset.Ico A B_top, ((w b * χ b : ℝ) : ℂ) * Andrica.Vendor.e (y_a / (b : ℝ))‖ ≤
      400000 * (1 + Real.log (X : ℝ)) * w B_top *
        (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ)) := by
  have hA1 : 1 ≤ A := by omega
  have hB1 : 1 ≤ B_top := by omega
  have hwB_nn : 0 ≤ w B_top := hw_nn B_top hB1
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  set m_top : ℕ := Nat.log 2 B_top + 1
  have hm_pow : B_top < 2 ^ m_top * A := by
    have h1 : B_top < 2 ^ m_top := Nat.lt_pow_succ_log_self (by norm_num) B_top
    have h2 : 2 ^ m_top ≤ 2 ^ m_top * A := Nat.le_mul_of_pos_right _ hA1
    omega
  have hmin_eq : min B_top (2 ^ m_top * A) = B_top := min_eq_left hm_pow.le
  let g : ℕ → ℂ := fun b ↦ ((w b * χ b : ℝ) : ℂ) * Andrica.Vendor.e (y_a / (b : ℝ))
  have hsplit := sum_Ico_dyadic_prefix_complex_t180 A B_top hAB.le g m_top
  rw [hmin_eq] at hsplit
  rw [hsplit]
  have hnorm_sum : ‖∑ m ∈ Finset.range m_top,
      ∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖ ≤
      ∑ m ∈ Finset.range m_top,
        ‖∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖ :=
    norm_sum_le _ _
  have hblock : ∀ m ∈ Finset.range m_top,
      ‖∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖ ≤
        200000 * w B_top * (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ)) := by
    intro m _
    set D' : ℕ := min B_top (2 ^ m * A)
    set B' : ℕ := min B_top (2 ^ (m + 1) * A)
    by_cases hDB : D' < B'
    · have hD_lt_Btop : D' < B_top := lt_of_lt_of_le hDB (min_le_left _ _)
      have hD_eq : D' = 2 ^ m * A := by
        dsimp [D'] at hD_lt_Btop ⊢
        rcases min_cases B_top (2 ^ m * A) with ⟨h, _⟩ | ⟨h, _⟩
        · omega
        · exact h
      have hA_le_D : A ≤ D' := by
        rw [hD_eq]
        exact Nat.le_mul_of_pos_left A (pow_pos (by norm_num) m)
      have hD24 : 24 ≤ D' := le_trans hA24 hA_le_D
      have hD1 : 1 ≤ D' := by omega
      have hB2 : B' ≤ 2 * D' := by
        calc B' ≤ 2 ^ (m + 1) * A := min_le_right _ _
          _ = 2 * (2 ^ m * A) := by ring
          _ = 2 * D' := by rw [hD_eq]
      have htype := hTypeI w hD24 hDB.le hB2 hy_pos
        (fun b hb ↦ hw_nn b (le_trans hD1 (Finset.mem_Ico.mp hb).1))
        (hw_nn B' (le_trans hD1 hDB.le))
        (fun i j hi hij hjB ↦ hw_mono (le_trans hD1 hi) hij)
      have hwB'_le : w B' ≤ w B_top := hw_mono (le_trans hD1 hDB.le) (min_le_left _ _)
      have hD_le_hi : (D' : ℝ) ≤ D_hi := hD_hi hD_lt_Btop
      have hfrac0 : (D' : ℝ) ^ 2 / y_a ≤ D_hi ^ 2 / y_a := by gcongr
      have hfrac1 : y_a ^ (1 / 6 : ℝ) * (D' : ℝ) ^ (1 / 3 : ℝ) ≤
          y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ) := by
        have hpow : (D' : ℝ) ^ (1 / 3 : ℝ) ≤ D_hi ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hD_le_hi (by norm_num)
        exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hy_pos.le _)
      have hbracket :
          (D' : ℝ) ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * (D' : ℝ) ^ (1 / 3 : ℝ) ≤
            D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ) := by
        linarith only [hfrac0, hfrac1]
      calc ‖∑ b ∈ Finset.Ico D' B', g b‖
          ≤ 200000 * w B' *
              ((D' : ℝ) ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * (D' : ℝ) ^ (1 / 3 : ℝ)) := htype
        _ ≤ 200000 * w B_top *
              (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ)) := by
            apply mul_le_mul (by gcongr) hbracket (by positivity) (by positivity)
    · have hIco : Finset.Ico D' B' = ∅ := Finset.Ico_eq_empty_of_le (not_lt.mp hDB)
      rw [hIco, Finset.sum_empty, norm_zero]
      positivity
  have hsum_le : ∑ m ∈ Finset.range m_top,
      ‖∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖ ≤
      (m_top : ℝ) * (200000 * w B_top *
        (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ))) := by
    calc ∑ m ∈ Finset.range m_top,
          ‖∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖
        ≤ ∑ _m ∈ Finset.range m_top,
            (200000 * w B_top *
              (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ))) :=
          Finset.sum_le_sum hblock
      _ = (m_top : ℝ) * (200000 * w B_top *
            (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hm_le : (m_top : ℝ) ≤ 2 * (1 + Real.log (X : ℝ)) := by
    have hlog_mono : Nat.log 2 B_top ≤ Nat.log 2 (2 * X) := Nat.log_mono_right hB_le
    have hlog_2X : Nat.log 2 (2 * X) = Nat.log 2 X + 1 := by
      rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    have hm_nat : m_top ≤ Nat.log 2 X + 2 := by dsimp [m_top]; omega
    have hm_R : (m_top : ℝ) ≤ (Nat.log 2 X : ℝ) + 2 := by exact_mod_cast hm_nat
    have hnat_log := nat_log_two_le_two_mul_log_t180 (by omega : 1 ≤ X)
    linarith
  have hRHS_nn : 0 ≤ 200000 * w B_top *
      (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ)) := by
    positivity
  calc ‖∑ m ∈ Finset.range m_top,
        ∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖
      ≤ (m_top : ℝ) * (200000 * w B_top *
          (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ))) :=
        hnorm_sum.trans hsum_le
    _ ≤ (2 * (1 + Real.log (X : ℝ))) *
          (200000 * w B_top *
            (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_right hm_le hRHS_nn
    _ = 400000 * (1 + Real.log (X : ℝ)) * w B_top *
          (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ)) := by ring

private lemma weyl_typeI_mul_rpow_eq_t180 {y K m : ℝ} (hy : 0 < y) (hK : 0 ≤ K) (hm : 0 < m) :
    (y / m) ^ (1 / 6 : ℝ) * (K / m) ^ (1 / 3 : ℝ) =
      y ^ (1 / 6 : ℝ) * K ^ (1 / 3 : ℝ) * (1 / Real.sqrt m) := by
  rw [Real.div_rpow hy.le hm.le, Real.div_rpow hK hm.le, Real.sqrt_eq_rpow]
  have hm_eq : m ^ (1 / 6 : ℝ) * m ^ (1 / 3 : ℝ) = m ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hm]
    norm_num
  calc (y ^ (1 / 6 : ℝ) / m ^ (1 / 6 : ℝ)) * (K ^ (1 / 3 : ℝ) / m ^ (1 / 3 : ℝ))
      = (y ^ (1 / 6 : ℝ) * K ^ (1 / 3 : ℝ)) / (m ^ (1 / 6 : ℝ) * m ^ (1 / 3 : ℝ)) := by ring
    _ = (y ^ (1 / 6 : ℝ) * K ^ (1 / 3 : ℝ)) / m ^ (1 / 2 : ℝ) := by rw [hm_eq]
    _ = y ^ (1 / 6 : ℝ) * K ^ (1 / 3 : ℝ) * (1 / m ^ (1 / 2 : ℝ)) := by ring

private lemma typeI_tail_bound_weyl_t180 {θ' : ℝ} (hθ_lo : 64 / 113 ≤ θ') (hθ_hi : θ' < 17 / 30)
    {M_max K_hi : ℕ} {X y : ℝ}
    (hX1 : 1 ≤ X)
    (hy_lo : X / 4 ≤ y) (hy_hi : y ≤ 2 * X ^ (1 + (1 / 15 - (3 / 4) * (17 / 30 - θ')) : ℝ))
    (hK_hi : (K_hi : ℝ) ≤ X ^ θ')
    (hM_hi : (M_max : ℝ) ≤ X ^ (2 * (2 / 15 - (3 / 2) * (17 / 30 - θ')) : ℝ)) :
    (M_max : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
      2 * Real.sqrt (M_max : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤
      8 * X ^ (1 / 2 - (17 / 30 - θ') / 10 : ℝ) := by
  set η : ℝ := 17 / 30 - θ'
  set j : ℝ := 1 / 15 - (3 / 4) * η
  set v : ℝ := 2 / 15 - (3 / 2) * η
  set β_band : ℝ := 1 / 2 - η / 10
  have hη_pos : 0 < η := by dsimp [η]; linarith only [hθ_hi]
  have hη_hi : η ≤ 1 / 3390 := by dsimp [η]; linarith only [hθ_lo]
  have hX_pos : 0 < X := by linarith
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have hterm0 : (M_max : ℝ) * ((K_hi : ℝ) ^ 2 / y) ≤ 4 * X ^ β_band := by
    have hK_hi_sq : (K_hi : ℝ) ^ 2 ≤ X ^ (2 * θ') := by
      have h1 : (K_hi : ℝ) ^ 2 ≤ (X ^ θ') ^ 2 := by gcongr
      rwa [rpow_sq_eq_t180 hX_pos.le] at h1
    have hdiv : (K_hi : ℝ) ^ 2 / y ≤ 4 * (X ^ (2 * θ') / X) := by
      have h1 : (K_hi : ℝ) ^ 2 / y ≤ X ^ (2 * θ') / (X / 4) :=
        (div_le_div_of_nonneg_right hK_hi_sq hy_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hy_lo)
      linarith only [h1, show X ^ (2 * θ') / (X / 4) = 4 * (X ^ (2 * θ') / X) by ring]
    have hEq0 : X ^ (2 * θ') / X = X ^ (2 * θ' - 1) := by
      rw [show X ^ (2 * θ') / X = X ^ (2 * θ') / X ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hX_pos]
    have hmul : (M_max : ℝ) * ((K_hi : ℝ) ^ 2 / y) ≤
        4 * (X ^ (2 * v) * X ^ (2 * θ' - 1)) := by
      have := mul_le_mul hM_hi (hdiv.trans (by rw [hEq0])) (by positivity) (by positivity)
      linarith only [this]
    have hEq_mul : X ^ (2 * v) * X ^ (2 * θ' - 1) = X ^ (2 * v + (2 * θ' - 1)) :=
      (Real.rpow_add hX_pos _ _).symm
    have hexp0 : 2 * v + (2 * θ' - 1) ≤ β_band := by
      dsimp [v, β_band, η]
      linarith only [hθ_hi]
    have hpow0 : X ^ (2 * v + (2 * θ' - 1)) ≤ X ^ β_band :=
      Real.rpow_le_rpow_of_exponent_le hX1 hexp0
    linarith only [hmul, hEq_mul, hpow0]
  have hterm1 : 2 * Real.sqrt (M_max : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤
      4 * X ^ β_band := by
    have hM_sqrt : Real.sqrt (M_max : ℝ) ≤ X ^ v := by
      rw [Real.sqrt_eq_rpow]
      have h1 : (M_max : ℝ) ^ (1 / 2 : ℝ) ≤ (X ^ (2 * v)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hM_hi (by norm_num)
      rw [← Real.rpow_mul hX_pos.le, show (2 * v) * (1 / 2 : ℝ) = v by ring] at h1
      exact h1
    have hy6 : y ^ (1 / 6 : ℝ) ≤ 2 * X ^ ((1 + j) / 6) := by
      have h1 : y ^ (1 / 6 : ℝ) ≤ (2 * X ^ (1 + j)) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow hy_pos.le hy_hi (by norm_num)
      have h2 : (2 * X ^ (1 + j)) ^ (1 / 6 : ℝ) =
          (2 : ℝ) ^ (1 / 6 : ℝ) * (X ^ (1 + j)) ^ (1 / 6 : ℝ) :=
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hX_pos.le _)
      have h2_le : (2 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 6 : ℝ) ≤ 1)
      have hx_eq : (X ^ (1 + j)) ^ (1 / 6 : ℝ) = X ^ ((1 + j) / 6) := by
        rw [← Real.rpow_mul hX_pos.le]; ring_nf
      rw [h2, hx_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hX_pos.le _))
    have hK3 : (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤ X ^ (θ' / 3) := by
      have h1 : (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤ (X ^ θ') ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hK_hi (by norm_num)
      rw [← Real.rpow_mul hX_pos.le, show θ' * (1 / 3 : ℝ) = θ' / 3 by ring] at h1
      exact h1
    have hprod : Real.sqrt (M_max : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤
        X ^ v * (2 * X ^ ((1 + j) / 6)) * X ^ (θ' / 3) := by
      have h1 : Real.sqrt (M_max : ℝ) * y ^ (1 / 6 : ℝ) ≤
          X ^ v * (2 * X ^ ((1 + j) / 6)) :=
        mul_le_mul hM_sqrt hy6 (Real.rpow_nonneg hy_pos.le _) (by positivity)
      exact mul_le_mul h1 hK3 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    have hEq_prod :
        X ^ v * (2 * X ^ ((1 + j) / 6)) * X ^ (θ' / 3) =
          2 * X ^ (v + (1 + j) / 6 + θ' / 3) := by
      rw [show X ^ v * (2 * X ^ ((1 + j) / 6)) * X ^ (θ' / 3) =
          2 * (X ^ v * X ^ ((1 + j) / 6) * X ^ (θ' / 3)) by ring,
        ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    have hexp1 : v + (1 + j) / 6 + θ' / 3 ≤ β_band := by
      dsimp [v, j, β_band, η]
      linarith only [hθ_hi]
    have hpow1 : X ^ (v + (1 + j) / 6 + θ' / 3) ≤ X ^ β_band :=
      Real.rpow_le_rpow_of_exponent_le hX1 hexp1
    have h2prod : Real.sqrt (M_max : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤
        2 * X ^ β_band := by
      linarith only [hprod, hEq_prod, hpow1]
    linarith only [h2prod]
  linarith only [hterm0, hterm1]

private lemma sum_Ioc_divisorsAntidiagonal_filter_le_eq_sigma_t180
    (K₀ S_max M : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ k ∈ Finset.Ioc K₀ S_max,
      ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ M), f ab.1 ab.2) =
      ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Ico (K₀ / a + 1) (S_max / a + 1), f a b := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun x _ ↦ ⟨x.2.1, x.2.2⟩)
    (fun y _ ↦ ⟨y.1 * y.2, (y.1, y.2)⟩)
    (fun x hx ↦ ?_)
    (fun y hy ↦ ?_)
    (fun x hx ↦ ?_)
    (fun y hy ↦ ?_)
    (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter,
      Nat.mem_divisorsAntidiagonal] at hx
    rcases hx with ⟨⟨hK, hS⟩, ⟨hmul, _⟩, haM⟩
    have ha_pos : 0 < x.2.1 := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hmul; omega)
    have hK_lt : K₀ < x.2.1 * x.2.2 := by rw [hmul]; exact hK
    have hS_le : x.2.1 * x.2.2 ≤ S_max := by rw [hmul]; exact hS
    have h1 : K₀ / x.2.1 + 1 ≤ x.2.2 :=
      Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul ha_pos).mpr (by rw [mul_comm]; exact hK_lt))
    have h2 : x.2.2 < S_max / x.2.1 + 1 :=
      Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ha_pos).mpr (by rw [mul_comm]; exact hS_le))
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico]
    exact ⟨⟨ha_pos, haM⟩, ⟨h1, h2⟩⟩
  · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico] at hy
    rcases hy with ⟨⟨ha1, haM⟩, ⟨hb1, hb2⟩⟩
    have hK_lt : K₀ < y.1 * y.2 := by
      have h1 : K₀ / y.1 < y.2 := by omega
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul ha1).mp h1
    have hS_le : y.1 * y.2 ≤ S_max := by
      have h2 : y.2 ≤ S_max / y.1 := by omega
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le ha1).mp h2
    have hne : y.1 * y.2 ≠ 0 := by omega
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter,
      Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨hK_lt, hS_le⟩, ⟨by simp [hne], haM⟩⟩
  · simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
    ext <;> simp [hx.2.1.1]
  · simp

private lemma norm_sum_I_one_band_le_t180
    {θ' : ℝ} (hθ_lo : 64 / 113 ≤ θ') (hθ_hi : θ' < 17 / 30)
    {χ : ℕ → ℝ} (hχ_mul : ∀ a b : ℕ, χ (a * b) = χ a * χ b) (hχ_abs : ∀ n : ℕ, |χ n| ≤ 1)
    (hTypeI : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      24 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
      (∀ b ∈ Finset.Ico D B, 0 ≤ w b) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B,
          ((w b * χ b : ℝ) : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)))
    {X K_hi K_lo V_cut : ℕ} {y : ℝ}
    (hX2 : 2 ≤ X)
    (hXdiff : (48 : ℝ) ≤ (X : ℝ) ^ (2 / 5 - 2 * (2 / 15 - (3 / 2) * (17 / 30 - θ')) : ℝ))
    (hK_hi : (K_hi : ℝ) ≤ (X : ℝ) ^ θ')
    (hK_lo : (X : ℝ) ^ (2 / 5 : ℝ) / 2 ≤ (K_lo : ℝ))
    (hV_hi : (V_cut : ℝ) ≤ (X : ℝ) ^ (2 / 15 - (3 / 2) * (17 / 30 - θ') : ℝ))
    (hV1 : 1 ≤ V_cut)
    (hy_lo : (X : ℝ) / 4 ≤ y)
    (hy_hi : y ≤ 2 * (X : ℝ) ^ (1 + (1 / 15 - (3 / 4) * (17 / 30 - θ')) : ℝ)) :
    ‖∑ k ∈ Finset.Ioc K_lo K_hi,
      ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
        (((χ k * (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ)) : ℝ) : ℂ) *
          Andrica.Vendor.e (y / (k : ℝ))‖ ≤
      3200000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (1 / 2 - (17 / 30 - θ') / 10 : ℝ) := by
  set η : ℝ := 17 / 30 - θ'
  set v : ℝ := 2 / 15 - (3 / 2) * η
  set β_band : ℝ := 1 / 2 - η / 10
  have hη_pos : 0 < η := by dsimp [η]; linarith only [hθ_hi]
  have hη_hi : η ≤ 1 / 3390 := by dsimp [η]; linarith only [hθ_lo]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have heq : (∑ k ∈ Finset.Ioc K_lo K_hi,
      ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
        (((χ k * (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ)) : ℝ) : ℂ) *
          Andrica.Vendor.e (y / (k : ℝ))) =
      ∑ a ∈ Finset.Icc 1 V_cut, ((χ a * (ArithmeticFunction.moebius a : ℝ) : ℝ) : ℂ) *
        ∑ b ∈ Finset.Ico (K_lo / a + 1) (K_hi / a + 1),
          ((Real.log (b : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ)) := by
    have hf : ∀ k ∈ Finset.Ioc K_lo K_hi,
        (∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
          (((χ k * (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ)) : ℝ) : ℂ) *
            Andrica.Vendor.e (y / (k : ℝ))) =
          ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
            ((χ ab.1 * (ArithmeticFunction.moebius ab.1 : ℝ) : ℝ) : ℂ) *
              (((Real.log (ab.2 : ℝ) * χ ab.2 : ℝ) : ℂ) *
                Andrica.Vendor.e ((y / (ab.1 : ℝ)) / (ab.2 : ℝ))) := by
      intro k _
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hmul : ab.1 * ab.2 = k := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hab).1).1
      rw [← hmul, hχ_mul ab.1 ab.2]
      push_cast
      rw [div_div]
      ring
    rw [Finset.sum_congr rfl hf,
      sum_Ioc_divisorsAntidiagonal_filter_le_eq_sigma_t180 K_lo K_hi V_cut
        (fun a b ↦ ((χ a * (ArithmeticFunction.moebius a : ℝ) : ℝ) : ℂ) *
          (((Real.log (b : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
  rw [heq]
  have hθ_le1 : θ' ≤ 1 := by linarith only [hθ_hi]
  have hK_hi_add1_le_2X : K_hi + 1 ≤ 2 * X := by
    have hK_le_X : (K_hi : ℝ) ≤ (X : ℝ) := hK_hi.trans
      ((Real.rpow_le_rpow_of_exponent_le hX1 hθ_le1).trans (by rw [Real.rpow_one]))
    have h1 : (K_hi : ℝ) + 1 ≤ 2 * (X : ℝ) := by
      have : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
      linarith only [hK_le_X, this]
    exact_mod_cast h1
  have hv_nn : 0 ≤ v := by dsimp [v]; linarith only [hη_hi]
  have hV_le_2v : (V_cut : ℝ) ≤ (X : ℝ) ^ (2 * v) :=
    hV_hi.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hv_nn]))
  have htri : ‖∑ a ∈ Finset.Icc 1 V_cut, ((χ a * (ArithmeticFunction.moebius a : ℝ) : ℝ) : ℂ) *
      ∑ b ∈ Finset.Ico (K_lo / a + 1) (K_hi / a + 1),
        ((Real.log (b : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))‖ ≤
      ∑ a ∈ Finset.Icc 1 V_cut,
        400000 * (1 + Real.log (X : ℝ)) ^ 2 *
          ((K_hi : ℝ) ^ 2 / y +
            y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haV : a ≤ V_cut := (Finset.mem_Icc.mp ha).2
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hmu : ‖((χ a * (ArithmeticFunction.moebius a : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hmo : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := a))
      exact (mul_le_mul (hχ_abs a) hmo (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    rw [norm_mul]
    have hmul1 : ‖((χ a * (ArithmeticFunction.moebius a : ℝ) : ℝ) : ℂ)‖ *
        ‖∑ b ∈ Finset.Ico (K_lo / a + 1) (K_hi / a + 1),
          ((Real.log (b : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))‖ ≤
        1 * ‖∑ b ∈ Finset.Ico (K_lo / a + 1) (K_hi / a + 1),
          ((Real.log (b : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))‖ :=
      mul_le_mul_of_nonneg_right hmu (norm_nonneg _)
    rw [one_mul] at hmul1
    refine hmul1.trans ?_
    by_cases hAB : K_lo / a + 1 < K_hi / a + 1
    · have hA24 : 24 ≤ K_lo / a + 1 := by
        have ha_hi : (a : ℝ) ≤ (X : ℝ) ^ (2 * v) :=
          (by exact_mod_cast haV : (a : ℝ) ≤ (V_cut : ℝ)).trans hV_le_2v
        have hKa_ge : (24 : ℝ) ≤ (K_lo : ℝ) / (a : ℝ) := by
          have h1 : ((X : ℝ) ^ (2 / 5 : ℝ) / 2) / (X : ℝ) ^ (2 * v) ≤ (K_lo : ℝ) / (a : ℝ) :=
            (div_le_div_of_nonneg_left (by positivity) ha_pos ha_hi).trans
              (div_le_div_of_nonneg_right hK_lo ha_pos.le)
          have h2 : ((X : ℝ) ^ (2 / 5 : ℝ) / 2) / (X : ℝ) ^ (2 * v) =
              (X : ℝ) ^ (2 / 5 - 2 * v) / 2 := by
            rw [show ((X : ℝ) ^ (2 / 5 : ℝ) / 2) / (X : ℝ) ^ (2 * v) =
                ((X : ℝ) ^ (2 / 5 : ℝ) / (X : ℝ) ^ (2 * v)) / 2 by ring,
              ← Real.rpow_sub hX_pos]
          linarith only [h1, h2, hXdiff]
        have hlt : K_lo < a * (K_lo / a + 1) := Nat.lt_mul_div_succ K_lo ha1
        have hltR : (K_lo : ℝ) < (a : ℝ) * ((K_lo / a + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        have hKa_lt : (K_lo : ℝ) / (a : ℝ) < ((K_lo / a + 1 : ℕ) : ℝ) :=
          (div_lt_iff₀ ha_pos).mpr (by rw [mul_comm]; exact hltR)
        have h24_R : (24 : ℝ) < ((K_lo / a + 1 : ℕ) : ℝ) := lt_of_le_of_lt hKa_ge hKa_lt
        exact_mod_cast h24_R.le
      have hB_le_2X : K_hi / a + 1 ≤ 2 * X :=
        (Nat.succ_le_succ (Nat.div_le_self K_hi a)).trans hK_hi_add1_le_2X
      have hy_a_pos : 0 < y / (a : ℝ) := div_pos hy_pos ha_pos
      have hD_hi : ∀ {D' : ℕ}, D' < K_hi / a + 1 → (D' : ℝ) ≤ (K_hi : ℝ) / (a : ℝ) := by
        intro D' hD'
        have hD_le : D' ≤ K_hi / a := by omega
        have hDa : D' * a ≤ K_hi := (Nat.le_div_iff_mul_le ha1).mp hD_le
        exact (le_div_iff₀ ha_pos).mpr (by exact_mod_cast hDa)
      have htype := norm_sum_Ico_dyadic_typeI_t180 hTypeI (fun b ↦ Real.log (b : ℝ))
        (fun b hb ↦ Real.log_nonneg (by exact_mod_cast hb))
        (fun i j hi hij ↦ Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hij))
        hA24 hAB hX2 hB_le_2X (by positivity) hD_hi hy_a_pos
      have hwB_le : Real.log ((K_hi / a + 1 : ℕ) : ℝ) ≤ 1 + Real.log (X : ℝ) := by
        have hB_pos : (0 : ℝ) < ((K_hi / a + 1 : ℕ) : ℝ) := by positivity
        have hle1 : Real.log ((K_hi / a + 1 : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
          Real.log_le_log hB_pos (by exact_mod_cast hB_le_2X)
        have hlog2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
          Real.log_mul (by norm_num) hX_pos.ne'
        linarith only [hle1, hlog2, Real.log_two_lt_d9]
      have heq0 : ((K_hi : ℝ) / (a : ℝ)) ^ 2 / (y / (a : ℝ)) ≤ (K_hi : ℝ) ^ 2 / y := by
        have heq0' : ((K_hi : ℝ) / (a : ℝ)) ^ 2 / (y / (a : ℝ)) = (K_hi : ℝ) ^ 2 / (y * (a : ℝ)) := by
          field_simp [ha_pos.ne']
        rw [heq0']
        have ha1_R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
        have hya : y ≤ y * (a : ℝ) := le_mul_of_one_le_right hy_pos.le ha1_R
        exact div_le_div_of_nonneg_left (sq_nonneg _) hy_pos hya
      have heq1 : (y / (a : ℝ)) ^ (1 / 6 : ℝ) * ((K_hi : ℝ) / (a : ℝ)) ^ (1 / 3 : ℝ) =
          y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ)) :=
        weyl_typeI_mul_rpow_eq_t180 hy_pos (Nat.cast_nonneg _) ha_pos
      rw [heq1] at htype
      have hbr_le :
          ((K_hi : ℝ) / (a : ℝ)) ^ 2 / (y / (a : ℝ)) +
            y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ)) ≤
            (K_hi : ℝ) ^ 2 / y +
              y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ)) := by
        linarith only [heq0]
      have hbr_nn : 0 ≤ ((K_hi : ℝ) / (a : ℝ)) ^ 2 / (y / (a : ℝ)) +
          y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ)) := by
        positivity
      calc ‖∑ b ∈ Finset.Ico (K_lo / a + 1) (K_hi / a + 1),
            ((Real.log (b : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))‖
          ≤ 400000 * (1 + Real.log (X : ℝ)) * Real.log ((K_hi / a + 1 : ℕ) : ℝ) *
              (((K_hi : ℝ) / (a : ℝ)) ^ 2 / (y / (a : ℝ)) +
                y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ))) := htype
        _ ≤ 400000 * (1 + Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) *
              ((K_hi : ℝ) ^ 2 / y +
                y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ))) := by
            have h1 : 400000 * (1 + Real.log (X : ℝ)) * Real.log ((K_hi / a + 1 : ℕ) : ℝ) ≤
                400000 * (1 + Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) := by gcongr
            exact mul_le_mul h1 hbr_le hbr_nn (by positivity)
        _ = 400000 * (1 + Real.log (X : ℝ)) ^ 2 *
              ((K_hi : ℝ) ^ 2 / y +
                y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ))) := by ring
    · have hIco : Finset.Ico (K_lo / a + 1) (K_hi / a + 1) = ∅ :=
        Finset.Ico_eq_empty_of_le (not_lt.mp hAB)
      rw [hIco, Finset.sum_empty, norm_zero]
      positivity
  have hsum_split :
      (∑ a ∈ Finset.Icc 1 V_cut,
        400000 * (1 + Real.log (X : ℝ)) ^ 2 *
          ((K_hi : ℝ) ^ 2 / y +
            y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ)))) ≤
        400000 * (1 + Real.log (X : ℝ)) ^ 2 *
          ((V_cut : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
            2 * Real.sqrt (V_cut : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp_rw [Finset.sum_add_distrib]
    have hs0 : ∑ _a ∈ Finset.Icc 1 V_cut, (K_hi : ℝ) ^ 2 / y =
        (V_cut : ℝ) * ((K_hi : ℝ) ^ 2 / y) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : V_cut + 1 - 1 = V_cut := by omega
      rw [this]
    have hs1 : ∑ a ∈ Finset.Icc 1 V_cut,
          y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ)) ≤
        2 * Real.sqrt (V_cut : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by
      simp_rw [← Finset.mul_sum]
      have hinv := sum_inv_sqrt_le_t180 V_cut
      have hfac_nn : 0 ≤ y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by positivity
      calc (y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) *
              ∑ a ∈ Finset.Icc 1 V_cut, (1 / Real.sqrt (a : ℝ))
          ≤ (y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) * (2 * Real.sqrt (V_cut : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv hfac_nn
        _ = 2 * Real.sqrt (V_cut : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by ring
    linarith only [hs0, hs1]
  have hsum_terms := typeI_tail_bound_weyl_t180 hθ_lo hθ_hi hX1 hy_lo hy_hi hK_hi hV_le_2v
  have hfinal : 400000 * (1 + Real.log (X : ℝ)) ^ 2 *
      ((V_cut : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
        2 * Real.sqrt (V_cut : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) ≤
      3200000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ β_band := by
    calc 400000 * (1 + Real.log (X : ℝ)) ^ 2 *
          ((V_cut : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
            2 * Real.sqrt (V_cut : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ))
        ≤ 400000 * (1 + Real.log (X : ℝ)) ^ 2 * (8 * (X : ℝ) ^ β_band) := by gcongr
      _ = 3200000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ β_band := by ring
  exact htri.trans (hsum_split.trans hfinal)

private lemma norm_sum_I_two_band_le_t180
    {θ' : ℝ} (hθ_lo : 64 / 113 ≤ θ') (hθ_hi : θ' < 17 / 30)
    {χ : ℕ → ℝ} (hχ_mul : ∀ a b : ℕ, χ (a * b) = χ a * χ b) (hχ_abs : ∀ n : ℕ, |χ n| ≤ 1)
    (hTypeI : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      24 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
      (∀ b ∈ Finset.Ico D B, 0 ≤ w b) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B,
          ((w b * χ b : ℝ) : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)))
    {X K_hi K_lo V_cut : ℕ} {y : ℝ}
    (hX2 : 2 ≤ X)
    (hXdiff : (48 : ℝ) ≤ (X : ℝ) ^ (2 / 5 - 2 * (2 / 15 - (3 / 2) * (17 / 30 - θ')) : ℝ))
    (hK_hi : (K_hi : ℝ) ≤ (X : ℝ) ^ θ')
    (hK_lo : (X : ℝ) ^ (2 / 5 : ℝ) / 2 ≤ (K_lo : ℝ))
    (hV_hi : (V_cut : ℝ) ≤ (X : ℝ) ^ (2 / 15 - (3 / 2) * (17 / 30 - θ') : ℝ))
    (hV1 : 1 ≤ V_cut)
    (hy_lo : (X : ℝ) / 4 ≤ y)
    (hy_hi : y ≤ 2 * (X : ℝ) ^ (1 + (1 / 15 - (3 / 4) * (17 / 30 - θ')) : ℝ)) :
    ‖∑ k ∈ Finset.Ioc K_lo K_hi,
      ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
        ((χ k * vaughanTypeICoeff V_cut mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))‖ ≤
      3200000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (1 / 2 - (17 / 30 - θ') / 10 : ℝ) := by
  set η : ℝ := 17 / 30 - θ'
  set v : ℝ := 2 / 15 - (3 / 2) * η
  set β_band : ℝ := 1 / 2 - η / 10
  have hη_pos : 0 < η := by dsimp [η]; linarith only [hθ_hi]
  have hη_hi : η ≤ 1 / 3390 := by dsimp [η]; linarith only [hθ_lo]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have heq : (∑ k ∈ Finset.Ioc K_lo K_hi,
      ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
        ((χ k * vaughanTypeICoeff V_cut mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))) =
      ∑ m ∈ Finset.Icc 1 (V_cut ^ 2), ((χ m * vaughanTypeICoeff V_cut m : ℝ) : ℂ) *
        ∑ b ∈ Finset.Ico (K_lo / m + 1) (K_hi / m + 1),
          (((1 : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ)) := by
    have hf : ∀ k ∈ Finset.Ioc K_lo K_hi,
        (∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
          ((χ k * vaughanTypeICoeff V_cut mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))) =
          ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
            ((χ mb.1 * vaughanTypeICoeff V_cut mb.1 : ℝ) : ℂ) *
              ((((1 : ℝ) * χ mb.2 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (mb.1 : ℝ)) / (mb.2 : ℝ))) := by
      intro k _
      refine Finset.sum_congr rfl fun mb hmb ↦ ?_
      have hmul : mb.1 * mb.2 = k := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hmb).1).1
      rw [← hmul, hχ_mul mb.1 mb.2]
      push_cast
      rw [div_div, one_mul]
      ring
    rw [Finset.sum_congr rfl hf,
      sum_Ioc_divisorsAntidiagonal_filter_le_eq_sigma_t180 K_lo K_hi (V_cut ^ 2)
        (fun m b ↦ ((χ m * vaughanTypeICoeff V_cut m : ℝ) : ℂ) *
          ((((1 : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
  rw [heq]
  have hV2_le_rpow : ((V_cut ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ (2 * v) := by
    have hmul : (V_cut : ℝ) ^ 2 ≤ ((X : ℝ) ^ v) ^ 2 := by gcongr
    rw [rpow_sq_eq_t180 hX_pos.le] at hmul
    push_cast
    exact hmul
  have hv2_le1 : 2 * v ≤ 1 := by dsimp [v]; linarith only [hη_pos]
  have hV2_le_X : V_cut ^ 2 ≤ X := by
    have h2 : (X : ℝ) ^ (2 * v) ≤ (X : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX1 hv2_le1
    exact_mod_cast hV2_le_rpow.trans h2
  have hθ_le1 : θ' ≤ 1 := by linarith only [hθ_hi]
  have hK_hi_add1_le_2X : K_hi + 1 ≤ 2 * X := by
    have hK_le_X : (K_hi : ℝ) ≤ (X : ℝ) := hK_hi.trans
      ((Real.rpow_le_rpow_of_exponent_le hX1 hθ_le1).trans (by rw [Real.rpow_one]))
    have h1 : (K_hi : ℝ) + 1 ≤ 2 * (X : ℝ) := by
      have : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
      linarith only [hK_le_X, this]
    exact_mod_cast h1
  have htri : ‖∑ m ∈ Finset.Icc 1 (V_cut ^ 2), ((χ m * vaughanTypeICoeff V_cut m : ℝ) : ℂ) *
      ∑ b ∈ Finset.Ico (K_lo / m + 1) (K_hi / m + 1),
        (((1 : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))‖ ≤
      ∑ m ∈ Finset.Icc 1 (V_cut ^ 2),
        400000 * (1 + Real.log (X : ℝ)) ^ 2 *
          ((K_hi : ℝ) ^ 2 / y +
            y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmV2 : m ≤ V_cut ^ 2 := (Finset.mem_Icc.mp hm).2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hc1_le : ‖((χ m * vaughanTypeICoeff V_cut m : ℝ) : ℂ)‖ ≤ 1 + Real.log (X : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hlogm : Real.log (m : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log hm_pos (by exact_mod_cast (hmV2.trans hV2_le_X))
      have hc : |vaughanTypeICoeff V_cut m| ≤ 1 + Real.log (X : ℝ) := by
        linarith only [abs_vaughanTypeICoeff_le V_cut m, hlogm]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_abs m)).trans hc
    rw [norm_mul]
    have hmul1 : ‖((χ m * vaughanTypeICoeff V_cut m : ℝ) : ℂ)‖ *
        ‖∑ b ∈ Finset.Ico (K_lo / m + 1) (K_hi / m + 1),
          (((1 : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))‖ ≤
        (1 + Real.log (X : ℝ)) *
          ‖∑ b ∈ Finset.Ico (K_lo / m + 1) (K_hi / m + 1),
            (((1 : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))‖ :=
      mul_le_mul_of_nonneg_right hc1_le (norm_nonneg _)
    refine hmul1.trans ?_
    by_cases hAB : K_lo / m + 1 < K_hi / m + 1
    · have hA24 : 24 ≤ K_lo / m + 1 := by
        have hm_hi : (m : ℝ) ≤ (X : ℝ) ^ (2 * v) :=
          (by exact_mod_cast hmV2 : (m : ℝ) ≤ ((V_cut ^ 2 : ℕ) : ℝ)).trans hV2_le_rpow
        have hKm_ge : (24 : ℝ) ≤ (K_lo : ℝ) / (m : ℝ) := by
          have h1 : ((X : ℝ) ^ (2 / 5 : ℝ) / 2) / (X : ℝ) ^ (2 * v) ≤ (K_lo : ℝ) / (m : ℝ) :=
            (div_le_div_of_nonneg_left (by positivity) hm_pos hm_hi).trans
              (div_le_div_of_nonneg_right hK_lo hm_pos.le)
          have h2 : ((X : ℝ) ^ (2 / 5 : ℝ) / 2) / (X : ℝ) ^ (2 * v) =
              (X : ℝ) ^ (2 / 5 - 2 * v) / 2 := by
            rw [show ((X : ℝ) ^ (2 / 5 : ℝ) / 2) / (X : ℝ) ^ (2 * v) =
                ((X : ℝ) ^ (2 / 5 : ℝ) / (X : ℝ) ^ (2 * v)) / 2 by ring,
              ← Real.rpow_sub hX_pos]
          linarith only [h1, h2, hXdiff]
        have hlt : K_lo < m * (K_lo / m + 1) := Nat.lt_mul_div_succ K_lo hm1
        have hltR : (K_lo : ℝ) < (m : ℝ) * ((K_lo / m + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        have hKm_lt : (K_lo : ℝ) / (m : ℝ) < ((K_lo / m + 1 : ℕ) : ℝ) :=
          (div_lt_iff₀ hm_pos).mpr (by rw [mul_comm]; exact hltR)
        have h24_R : (24 : ℝ) < ((K_lo / m + 1 : ℕ) : ℝ) := lt_of_le_of_lt hKm_ge hKm_lt
        exact_mod_cast h24_R.le
      have hB_le_2X : K_hi / m + 1 ≤ 2 * X :=
        (Nat.succ_le_succ (Nat.div_le_self K_hi m)).trans hK_hi_add1_le_2X
      have hy_m_pos : 0 < y / (m : ℝ) := div_pos hy_pos hm_pos
      have hD_hi : ∀ {D' : ℕ}, D' < K_hi / m + 1 → (D' : ℝ) ≤ (K_hi : ℝ) / (m : ℝ) := by
        intro D' hD'
        have hD_le : D' ≤ K_hi / m := by omega
        have hDm : D' * m ≤ K_hi := (Nat.le_div_iff_mul_le hm1).mp hD_le
        exact (le_div_iff₀ hm_pos).mpr (by exact_mod_cast hDm)
      have htype := norm_sum_Ico_dyadic_typeI_t180 hTypeI (fun _ ↦ (1 : ℝ))
        (fun _ _ ↦ by norm_num) (fun _ _ _ _ ↦ le_rfl)
        hA24 hAB hX2 hB_le_2X (by positivity) hD_hi hy_m_pos
      have heq0 : ((K_hi : ℝ) / (m : ℝ)) ^ 2 / (y / (m : ℝ)) ≤ (K_hi : ℝ) ^ 2 / y := by
        have heq0' : ((K_hi : ℝ) / (m : ℝ)) ^ 2 / (y / (m : ℝ)) = (K_hi : ℝ) ^ 2 / (y * (m : ℝ)) := by
          field_simp [hm_pos.ne']
        rw [heq0']
        have hm1_R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hym : y ≤ y * (m : ℝ) := le_mul_of_one_le_right hy_pos.le hm1_R
        exact div_le_div_of_nonneg_left (sq_nonneg _) hy_pos hym
      have heq1 : (y / (m : ℝ)) ^ (1 / 6 : ℝ) * ((K_hi : ℝ) / (m : ℝ)) ^ (1 / 3 : ℝ) =
          y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)) :=
        weyl_typeI_mul_rpow_eq_t180 hy_pos (Nat.cast_nonneg _) hm_pos
      rw [mul_one, heq1] at htype
      have hbr_le :
          ((K_hi : ℝ) / (m : ℝ)) ^ 2 / (y / (m : ℝ)) +
            y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)) ≤
            (K_hi : ℝ) ^ 2 / y +
              y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)) := by
        linarith only [heq0]
      calc (1 + Real.log (X : ℝ)) *
            ‖∑ b ∈ Finset.Ico (K_lo / m + 1) (K_hi / m + 1),
              (((1 : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))‖
          ≤ (1 + Real.log (X : ℝ)) * (400000 * (1 + Real.log (X : ℝ)) *
              (((K_hi : ℝ) / (m : ℝ)) ^ 2 / (y / (m : ℝ)) +
                y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left htype (by positivity)
        _ ≤ (1 + Real.log (X : ℝ)) * (400000 * (1 + Real.log (X : ℝ)) *
              ((K_hi : ℝ) ^ 2 / y +
                y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hbr_le (by positivity)
        _ = 400000 * (1 + Real.log (X : ℝ)) ^ 2 *
              ((K_hi : ℝ) ^ 2 / y +
                y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ))) := by ring
    · have hIco : Finset.Ico (K_lo / m + 1) (K_hi / m + 1) = ∅ :=
        Finset.Ico_eq_empty_of_le (not_lt.mp hAB)
      rw [hIco, Finset.sum_empty, norm_zero, mul_zero]
      positivity
  have hsum_split :
      (∑ m ∈ Finset.Icc 1 (V_cut ^ 2),
        400000 * (1 + Real.log (X : ℝ)) ^ 2 *
          ((K_hi : ℝ) ^ 2 / y +
            y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)))) ≤
        400000 * (1 + Real.log (X : ℝ)) ^ 2 *
          (((V_cut ^ 2 : ℕ) : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
            2 * Real.sqrt ((V_cut ^ 2 : ℕ) : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp_rw [Finset.sum_add_distrib]
    have hV2_pos : 1 ≤ V_cut ^ 2 := Nat.one_le_pow 2 V_cut hV1
    have hs0 : ∑ _m ∈ Finset.Icc 1 (V_cut ^ 2), (K_hi : ℝ) ^ 2 / y =
        ((V_cut ^ 2 : ℕ) : ℝ) * ((K_hi : ℝ) ^ 2 / y) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : V_cut ^ 2 + 1 - 1 = V_cut ^ 2 := by omega
      rw [this]
    have hs1 : ∑ m ∈ Finset.Icc 1 (V_cut ^ 2),
          y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)) ≤
        2 * Real.sqrt ((V_cut ^ 2 : ℕ) : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by
      simp_rw [← Finset.mul_sum]
      have hinv := sum_inv_sqrt_le_t180 (V_cut ^ 2)
      have hfac_nn : 0 ≤ y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by positivity
      calc (y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) *
              ∑ m ∈ Finset.Icc 1 (V_cut ^ 2), (1 / Real.sqrt (m : ℝ))
          ≤ (y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) *
              (2 * Real.sqrt ((V_cut ^ 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv hfac_nn
        _ = 2 * Real.sqrt ((V_cut ^ 2 : ℕ) : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by ring
    linarith only [hs0, hs1]
  have hsum_terms := typeI_tail_bound_weyl_t180 hθ_lo hθ_hi hX1 hy_lo hy_hi hK_hi hV2_le_rpow
  have hfinal : 400000 * (1 + Real.log (X : ℝ)) ^ 2 *
      (((V_cut ^ 2 : ℕ) : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
        2 * Real.sqrt ((V_cut ^ 2 : ℕ) : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) ≤
      3200000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ β_band := by
    calc 400000 * (1 + Real.log (X : ℝ)) ^ 2 *
          (((V_cut ^ 2 : ℕ) : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
            2 * Real.sqrt ((V_cut ^ 2 : ℕ) : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ))
        ≤ 400000 * (1 + Real.log (X : ℝ)) ^ 2 * (8 * (X : ℝ) ^ β_band) := by gcongr
      _ = 3200000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ β_band := by ring
  exact htri.trans (hsum_split.trans hfinal)

private noncomputable def typeIIBlockZ_t180
    (χ : ℕ → ℝ) (V_cut M₁ R₁ K_lo K_hi : ℕ) (X_num : ℝ) (h : ℕ) : ℂ :=
  ∑ m ∈ Finset.Ico M₁ (2 * M₁),
    ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
      ∑ r ∈ (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
        ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
          Andrica.Vendor.e (X_num * (h : ℝ) / ((m * r : ℕ) : ℝ))

private lemma typeII_arith_bound_t180
    {θ' : ℝ} (hθ_lo : 64 / 113 ≤ θ') (hθ_hi : θ' < 17 / 30)
    {X Q M_in M_out : ℕ} {X_num L1 ε : ℝ}
    (hX1 : (1 : ℝ) ≤ (X : ℝ))
    (hXnum_lo : (X : ℝ) / 4 ≤ X_num) (hXnum_hi : X_num ≤ (X : ℝ))
    (hM_in : 1 ≤ M_in) (hM_out : 5 ≤ M_out) (h_le : M_in ≤ M_out)
    (hQ1 : 1 ≤ Q)
    (hQ_lo : (X : ℝ) ^ (2 / 15 - (3 / 2) * (17 / 30 - θ') : ℝ) / 2 ≤ (Q : ℝ))
    (hQ_hi : (Q : ℝ) ≤ (X : ℝ) ^ (2 / 15 - (3 / 2) * (17 / 30 - θ') : ℝ))
    (hprod_hi : (M_in : ℝ) * (M_out : ℝ) ≤ (X : ℝ) ^ θ')
    (hprod_lo : (X : ℝ) ^ (2 / 5 : ℝ) / 2 ≤ 4 * ((M_in : ℝ) * (M_out : ℝ)))
    (hL1_ge1 : 1 ≤ L1)
    (hlog2Min : 1 + Real.log (2 * (M_in : ℝ)) ≤ 2 * L1)
    (_hε_nn : 0 ≤ ε) (hε_hi : ε ≤ (17 / 30 - θ') / 20) :
    ((M_out : ℝ) * (M_in : ℝ) / (Q : ℝ)) *
      (8 * (M_out : ℝ) * (M_in : ℝ) * (1 + Real.log (2 * (M_in : ℝ))) +
        128 * (M_in : ℝ) * (Q : ℝ) *
          (32 * (((2 * M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2) / X_num) +
            64 * (X_num * (Q : ℝ) / ((M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2)) +
            800 * Real.sqrt (X_num * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2)))) *
      (X : ℝ) ^ ε ≤
      192544 * L1 * (X : ℝ) ^ (1 - (17 / 30 - θ') / 5 : ℝ) := by
  set η : ℝ := 17 / 30 - θ'
  set v : ℝ := 2 / 15 - (3 / 2) * η
  set target : ℝ := 1 - η / 5
  have hη_pos : 0 < η := by dsimp [η]; linarith only [hθ_hi]
  have hη_hi : η ≤ 1 / 3390 := by dsimp [η]; linarith only [hθ_lo]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hXnum_pos : 0 < X_num := lt_of_lt_of_le (by positivity) hXnum_lo
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hMin_pos : (0 : ℝ) < (M_in : ℝ) := by exact_mod_cast hM_in
  have hMout_pos : (0 : ℝ) < (M_out : ℝ) := by exact_mod_cast (by omega : 0 < M_out)
  have hle_R : (M_in : ℝ) ≤ (M_out : ℝ) := by exact_mod_cast h_le
  have hMin_hi : (M_in : ℝ) ≤ (X : ℝ) ^ (θ' / 2) := by
    have hsq1 : (M_in : ℝ) ^ 2 ≤ (M_in : ℝ) * (M_out : ℝ) := by nlinarith only [hle_R, hMin_pos]
    have hsq2 : (M_in : ℝ) ^ 2 ≤ ((X : ℝ) ^ (θ' / 2)) ^ 2 := by
      rw [rpow_sq_eq_t180 hX_pos.le, show 2 * (θ' / 2) = θ' by ring]
      exact hsq1.trans hprod_hi
    exact (pow_le_pow_iff_left₀ hMin_pos.le (by positivity) (by norm_num : 2 ≠ 0)).mp hsq2
  have hMout_lo : (X : ℝ) ^ (1 / 5 : ℝ) / 3 ≤ (M_out : ℝ) := by
    have hsq1 : (M_in : ℝ) * (M_out : ℝ) ≤ (M_out : ℝ) ^ 2 := by nlinarith only [hle_R, hMout_pos]
    have hsq2 : ((X : ℝ) ^ (1 / 5 : ℝ) / 3) ^ 2 ≤ (M_out : ℝ) ^ 2 := by
      rw [div_pow, rpow_sq_eq_t180 hX_pos.le]
      norm_num
      linarith only [hprod_lo, hsq1, Real.rpow_nonneg hX_pos.le (2 / 5 : ℝ)]
    exact (pow_le_pow_iff_left₀ (by positivity) hMout_pos.le (by norm_num : 2 ≠ 0)).mp hsq2
  have hterm1 : (((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) * (X : ℝ) ^ ε ≤
      2 * (X : ℝ) ^ target := by
    have hsq : ((M_out : ℝ) * (M_in : ℝ)) ^ 2 ≤ (X : ℝ) ^ (2 * θ') := by
      have h1 : ((M_out : ℝ) * (M_in : ℝ)) ^ 2 ≤ ((X : ℝ) ^ θ') ^ 2 := by
        have hmr : (M_out : ℝ) * (M_in : ℝ) ≤ (X : ℝ) ^ θ' := by
          rw [mul_comm]; exact hprod_hi
        gcongr
      rwa [rpow_sq_eq_t180 hX_pos.le] at h1
    have hdiv : ((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ) ≤
        (X : ℝ) ^ (2 * θ') / ((X : ℝ) ^ v / 2) :=
      (div_le_div_of_nonneg_right hsq hQ_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hQ_lo)
    have hEq : (X : ℝ) ^ (2 * θ') / ((X : ℝ) ^ v / 2) =
        2 * (X : ℝ) ^ (2 * θ' - v) := by
      rw [show (X : ℝ) ^ (2 * θ') / ((X : ℝ) ^ v / 2) =
          2 * ((X : ℝ) ^ (2 * θ') / (X : ℝ) ^ v) by ring,
        ← Real.rpow_sub hX_pos]
    have hmul : (((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) * (X : ℝ) ^ ε ≤
        2 * (X : ℝ) ^ (2 * θ' - v + ε) := by
      calc (((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) * (X : ℝ) ^ ε
          ≤ (2 * (X : ℝ) ^ (2 * θ' - v)) * (X : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right (hdiv.trans hEq.le) (Real.rpow_nonneg hX_pos.le _)
        _ = 2 * ((X : ℝ) ^ (2 * θ' - v) * (X : ℝ) ^ ε) := by ring
        _ = 2 * (X : ℝ) ^ (2 * θ' - v + ε) := by rw [← Real.rpow_add hX_pos]
    have hexp1 : 2 * θ' - v + ε ≤ target := by
      dsimp [v, target, η] at hε_hi ⊢
      linarith only [hε_hi, hθ_hi]
    have hpow : (X : ℝ) ^ (2 * θ' - v + ε) ≤ (X : ℝ) ^ target :=
      Real.rpow_le_rpow_of_exponent_le hX1 hexp1
    linarith only [hmul, hpow]
  have hterm2 : (4 * (((M_out : ℝ) * (M_in : ℝ)) ^ 4 / ((M_out : ℝ) * X_num))) * (X : ℝ) ^ ε ≤
      16 * (X : ℝ) ^ target := by
    have hident : 4 * (((M_out : ℝ) * (M_in : ℝ)) ^ 4 / ((M_out : ℝ) * X_num)) =
        4 * ((((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ)) / X_num) := by
      field_simp [hMout_pos.ne', hXnum_pos.ne']
    rw [hident]
    have hle_X4 : 4 * ((((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ)) / X_num) ≤
        16 * ((((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ)) / (X : ℝ)) := by
      have h1 : (((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ)) / X_num ≤
          (((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ)) / ((X : ℝ) / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hXnum_lo
      linarith only [h1, show (((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ)) / ((X : ℝ) / 4) =
        4 * ((((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ)) / (X : ℝ)) by ring]
    have hpow3 : ((M_in : ℝ) * (M_out : ℝ)) ^ 3 ≤ (X : ℝ) ^ (3 * θ') := by
      have h1 : ((M_in : ℝ) * (M_out : ℝ)) ^ 3 ≤ ((X : ℝ) ^ θ') ^ 3 := by gcongr
      rw [← Real.rpow_natCast ((X : ℝ) ^ θ'), ← Real.rpow_mul hX_pos.le,
        show θ' * ((3 : ℕ) : ℝ) = 3 * θ' by norm_num; ring] at h1
      exact h1
    have hnum : ((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ) ≤
        (X : ℝ) ^ (3 * θ') * (X : ℝ) ^ (θ' / 2) :=
      mul_le_mul hpow3 hMin_hi hMin_pos.le (by positivity)
    have hdiv : (((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ)) / (X : ℝ) ≤
        (X : ℝ) ^ (3 * θ' + θ' / 2 - 1) := by
      have h1 : (X : ℝ) ^ (3 * θ') * (X : ℝ) ^ (θ' / 2) / (X : ℝ) =
          (X : ℝ) ^ (3 * θ' + θ' / 2 - 1) := by
        rw [← Real.rpow_add hX_pos,
          show (X : ℝ) ^ (3 * θ' + θ' / 2) / (X : ℝ) =
            (X : ℝ) ^ (3 * θ' + θ' / 2) / (X : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hX_pos]
      linarith only [div_le_div_of_nonneg_right hnum hX_pos.le, h1]
    have hmul : (4 * ((((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ)) / X_num)) * (X : ℝ) ^ ε ≤
        16 * (X : ℝ) ^ (3 * θ' + θ' / 2 - 1 + ε) := by
      calc (4 * ((((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ)) / X_num)) * (X : ℝ) ^ ε
          ≤ (16 * ((((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ)) / (X : ℝ))) * (X : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right hle_X4 (Real.rpow_nonneg hX_pos.le _)
        _ ≤ (16 * (X : ℝ) ^ (3 * θ' + θ' / 2 - 1)) * (X : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num))
              (Real.rpow_nonneg hX_pos.le _)
        _ = 16 * ((X : ℝ) ^ (3 * θ' + θ' / 2 - 1) * (X : ℝ) ^ ε) := by ring
        _ = 16 * (X : ℝ) ^ (3 * θ' + θ' / 2 - 1 + ε) := by rw [← Real.rpow_add hX_pos]
    have hexp2 : 3 * θ' + θ' / 2 - 1 + ε ≤ target := by
      dsimp [target, η] at hε_hi ⊢
      linarith only [hε_hi, hθ_lo, hθ_hi]
    have hpow : (X : ℝ) ^ (3 * θ' + θ' / 2 - 1 + ε) ≤ (X : ℝ) ^ target :=
      Real.rpow_le_rpow_of_exponent_le hX1 hexp2
    linarith only [hmul, hpow]
  have hterm3 : (X_num * (Q : ℝ) / (M_out : ℝ)) * (X : ℝ) ^ ε ≤ 3 * (X : ℝ) ^ target := by
    have hnum : X_num * (Q : ℝ) ≤ (X : ℝ) ^ (1 + v) := by
      have h1 : X_num * (Q : ℝ) ≤ (X : ℝ) * (X : ℝ) ^ v :=
        mul_le_mul hXnum_hi hQ_hi (Nat.cast_nonneg _) hX_pos.le
      have h2 : (X : ℝ) * (X : ℝ) ^ v = (X : ℝ) ^ (1 + v) := by
        rw [show (X : ℝ) * (X : ℝ) ^ v =
            (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ v by rw [Real.rpow_one],
          ← Real.rpow_add hX_pos]
      linarith only [h1, h2]
    have hdiv : X_num * (Q : ℝ) / (M_out : ℝ) ≤
        (X : ℝ) ^ (1 + v) / ((X : ℝ) ^ (1 / 5 : ℝ) / 3) :=
      (div_le_div_of_nonneg_right hnum hMout_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hMout_lo)
    have hEq : (X : ℝ) ^ (1 + v) / ((X : ℝ) ^ (1 / 5 : ℝ) / 3) =
        3 * (X : ℝ) ^ (1 + v - 1 / 5) := by
      rw [show (X : ℝ) ^ (1 + v) / ((X : ℝ) ^ (1 / 5 : ℝ) / 3) =
          3 * ((X : ℝ) ^ (1 + v) / (X : ℝ) ^ (1 / 5 : ℝ)) by ring,
        ← Real.rpow_sub hX_pos]
    have hmul : (X_num * (Q : ℝ) / (M_out : ℝ)) * (X : ℝ) ^ ε ≤
        3 * (X : ℝ) ^ (1 + v - 1 / 5 + ε) := by
      calc (X_num * (Q : ℝ) / (M_out : ℝ)) * (X : ℝ) ^ ε
          ≤ (3 * (X : ℝ) ^ (1 + v - 1 / 5)) * (X : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right (hdiv.trans hEq.le) (Real.rpow_nonneg hX_pos.le _)
        _ = 3 * ((X : ℝ) ^ (1 + v - 1 / 5) * (X : ℝ) ^ ε) := by ring
        _ = 3 * (X : ℝ) ^ (1 + v - 1 / 5 + ε) := by rw [← Real.rpow_add hX_pos]
    have hexp3 : 1 + v - 1 / 5 + ε ≤ target := by
      dsimp [v, target, η] at hε_hi ⊢
      linarith only [hε_hi, hθ_lo, hθ_hi]
    have hpow : (X : ℝ) ^ (1 + v - 1 / 5 + ε) ≤ (X : ℝ) ^ target :=
      Real.rpow_le_rpow_of_exponent_le hX1 hexp3
    linarith only [hmul, hpow]
  have hterm4 : (((M_out : ℝ) * (M_in : ℝ) ^ 2) *
      Real.sqrt (X_num * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2))) * (X : ℝ) ^ ε ≤
      (X : ℝ) ^ target := by
    set W : ℝ := (M_out : ℝ) * (M_in : ℝ) ^ 2
    have hW_pos : 0 < W := by dsimp [W]; positivity
    have hsqrt_le_full : Real.sqrt (X_num * (Q : ℝ) / W) ≤ Real.sqrt ((X : ℝ) * (Q : ℝ) / W) := by
      apply Real.sqrt_le_sqrt
      gcongr
    have hW_mul : W * Real.sqrt ((X : ℝ) * (Q : ℝ) / W) = Real.sqrt (W * ((X : ℝ) * (Q : ℝ))) := by
      calc W * Real.sqrt ((X : ℝ) * (Q : ℝ) / W)
          = Real.sqrt (W ^ 2) * Real.sqrt ((X : ℝ) * (Q : ℝ) / W) := by rw [Real.sqrt_sq hW_pos.le]
        _ = Real.sqrt (W ^ 2 * ((X : ℝ) * (Q : ℝ) / W)) := (Real.sqrt_mul (sq_nonneg W) _).symm
        _ = Real.sqrt (W * ((X : ℝ) * (Q : ℝ))) := by congr 1; field_simp [hW_pos.ne']
    have hW_le : W ≤ (X : ℝ) ^ (θ' + θ' / 2) := by
      have h1 : W = ((M_in : ℝ) * (M_out : ℝ)) * (M_in : ℝ) := by dsimp [W]; ring
      rw [h1]
      have h2 := mul_le_mul hprod_hi hMin_hi hMin_pos.le (by positivity)
      rwa [← Real.rpow_add hX_pos] at h2
    have hprod_le : W * ((X : ℝ) * (Q : ℝ)) ≤ ((X : ℝ) ^ ((θ' + θ' / 2 + 1 + v) / 2)) ^ 2 := by
      have h1 : W * ((X : ℝ) * (Q : ℝ)) ≤
          (X : ℝ) ^ (θ' + θ' / 2) * ((X : ℝ) * (X : ℝ) ^ v) :=
        mul_le_mul hW_le (mul_le_mul_of_nonneg_left hQ_hi hX_pos.le) (by positivity) (by positivity)
      have h2 : (X : ℝ) ^ (θ' + θ' / 2) * ((X : ℝ) * (X : ℝ) ^ v) =
          (X : ℝ) ^ (θ' + θ' / 2 + 1 + v) := by
        rw [show (X : ℝ) * (X : ℝ) ^ v =
            (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ v by rw [Real.rpow_one],
          ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
        ring_nf
      have h3 : ((X : ℝ) ^ ((θ' + θ' / 2 + 1 + v) / 2)) ^ 2 = (X : ℝ) ^ (θ' + θ' / 2 + 1 + v) := by
        rw [rpow_sq_eq_t180 hX_pos.le]; ring_nf
      linarith only [h1, h2, h3]
    have hsqrt_le : W * Real.sqrt (X_num * (Q : ℝ) / W) ≤ (X : ℝ) ^ ((θ' + θ' / 2 + 1 + v) / 2) := by
      calc W * Real.sqrt (X_num * (Q : ℝ) / W)
          ≤ W * Real.sqrt ((X : ℝ) * (Q : ℝ) / W) := mul_le_mul_of_nonneg_left hsqrt_le_full hW_pos.le
        _ = Real.sqrt (W * ((X : ℝ) * (Q : ℝ))) := hW_mul
        _ ≤ Real.sqrt (((X : ℝ) ^ ((θ' + θ' / 2 + 1 + v) / 2)) ^ 2) := Real.sqrt_le_sqrt hprod_le
        _ = (X : ℝ) ^ ((θ' + θ' / 2 + 1 + v) / 2) := Real.sqrt_sq (Real.rpow_nonneg hX_pos.le _)
    have hmul : (W * Real.sqrt (X_num * (Q : ℝ) / W)) * (X : ℝ) ^ ε ≤
        (X : ℝ) ^ ((θ' + θ' / 2 + 1 + v) / 2 + ε) := by
      calc (W * Real.sqrt (X_num * (Q : ℝ) / W)) * (X : ℝ) ^ ε
          ≤ (X : ℝ) ^ ((θ' + θ' / 2 + 1 + v) / 2) * (X : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right hsqrt_le (Real.rpow_nonneg hX_pos.le _)
        _ = (X : ℝ) ^ ((θ' + θ' / 2 + 1 + v) / 2 + ε) := by rw [← Real.rpow_add hX_pos]
    have hexp4 : (θ' + θ' / 2 + 1 + v) / 2 + ε ≤ target := by
      dsimp [v, target, η] at hε_hi ⊢
      linarith only [hε_hi, hθ_lo, hθ_hi]
    have hpow : (X : ℝ) ^ ((θ' + θ' / 2 + 1 + v) / 2 + ε) ≤ (X : ℝ) ^ target :=
      Real.rpow_le_rpow_of_exponent_le hX1 hexp4
    exact hmul.trans hpow
  have hbr1 :
      ((M_out : ℝ) * (M_in : ℝ) / (Q : ℝ)) *
        (8 * (M_out : ℝ) * (M_in : ℝ) * (1 + Real.log (2 * (M_in : ℝ))) +
          128 * (M_in : ℝ) * (Q : ℝ) *
            (32 * (((2 * M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2) / X_num) +
              64 * (X_num * (Q : ℝ) / ((M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2)) +
              800 * Real.sqrt (X_num * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2)))) ≤
        ((M_out : ℝ) * (M_in : ℝ) / (Q : ℝ)) *
          (8 * (M_out : ℝ) * (M_in : ℝ) * (2 * L1) +
            128 * (M_in : ℝ) * (Q : ℝ) *
              (32 * (((2 * M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2) / X_num) +
                64 * (X_num * (Q : ℝ) / ((M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2)) +
                800 * Real.sqrt (X_num * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2)))) := by
    have h1log : 8 * (M_out : ℝ) * (M_in : ℝ) * (1 + Real.log (2 * (M_in : ℝ))) ≤
        8 * (M_out : ℝ) * (M_in : ℝ) * (2 * L1) :=
      mul_le_mul_of_nonneg_left hlog2Min (by positivity)
    exact mul_le_mul_of_nonneg_left (add_le_add h1log le_rfl) (by positivity)
  have hid :
      ((M_out : ℝ) * (M_in : ℝ) / (Q : ℝ)) *
        (8 * (M_out : ℝ) * (M_in : ℝ) * (2 * L1) +
          128 * (M_in : ℝ) * (Q : ℝ) *
            (32 * (((2 * M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2) / X_num) +
              64 * (X_num * (Q : ℝ) / ((M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2)) +
              800 * Real.sqrt (X_num * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2)))) =
        16 * L1 * (((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) +
          4096 * (4 * (((M_out : ℝ) * (M_in : ℝ)) ^ 4 / ((M_out : ℝ) * X_num))) +
          8192 * (X_num * (Q : ℝ) / (M_out : ℝ)) +
          102400 * (((M_out : ℝ) * (M_in : ℝ) ^ 2) *
            Real.sqrt (X_num * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2))) := by
    field_simp [hQ_pos.ne', hMout_pos.ne', hMin_pos.ne', hXnum_pos.ne']
    ring
  have hmul_eps := mul_le_mul_of_nonneg_right hbr1 (Real.rpow_nonneg hX_pos.le ε)
  rw [hid] at hmul_eps
  have hdistrib :
      (16 * L1 * (((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) +
          4096 * (4 * (((M_out : ℝ) * (M_in : ℝ)) ^ 4 / ((M_out : ℝ) * X_num))) +
          8192 * (X_num * (Q : ℝ) / (M_out : ℝ)) +
          102400 * (((M_out : ℝ) * (M_in : ℝ) ^ 2) *
            Real.sqrt (X_num * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2)))) * (X : ℝ) ^ ε =
        16 * L1 * ((((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) * (X : ℝ) ^ ε) +
          4096 * ((4 * (((M_out : ℝ) * (M_in : ℝ)) ^ 4 / ((M_out : ℝ) * X_num))) * (X : ℝ) ^ ε) +
          8192 * ((X_num * (Q : ℝ) / (M_out : ℝ)) * (X : ℝ) ^ ε) +
          102400 * ((((M_out : ℝ) * (M_in : ℝ) ^ 2) *
            Real.sqrt (X_num * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2))) * (X : ℝ) ^ ε) := by
    ring
  rw [hdistrib] at hmul_eps
  have hXt_nn : 0 ≤ (X : ℝ) ^ target := Real.rpow_nonneg hX_pos.le _
  have hX_le_L1 : (X : ℝ) ^ target ≤ L1 * (X : ℝ) ^ target :=
    le_mul_of_one_le_left hXt_nn hL1_ge1
  have hterm1_L :
      16 * L1 * ((((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) * (X : ℝ) ^ ε) ≤
        32 * L1 * (X : ℝ) ^ target := by
    have := mul_le_mul_of_nonneg_left hterm1 (by linarith : 0 ≤ 16 * L1)
    linarith only [this]
  linarith only [hmul_eps, hterm1_L, hterm2, hterm3, hterm4, hX_le_L1]

private lemma norm_sum_typeII_block_t180
    {θ' : ℝ} (hθ_lo : 64 / 113 ≤ θ') (hθ_hi : θ' < 17 / 30)
    (χ : ℕ → ℝ) (hχ_abs : ∀ n : ℕ, |χ n| ≤ 1)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hdiv_le : ∀ m : ℕ, 1 ≤ m →
      (m.divisors.card : ℝ) ≤ C₀ * (m : ℝ) ^ ((17 / 30 - θ') / 40 : ℝ))
    {X H₀ M₁ R₁ K_lo K_hi V_cut Q J2 : ℕ} {X_num : ℝ}
    (hX1 : (1 : ℝ) ≤ (X : ℝ))
    (hXnum_lo : (X : ℝ) / 4 ≤ X_num) (hXnum_hi : X_num ≤ (X : ℝ))
    (hH₀ : 1 ≤ H₀) (hM₁5 : 5 ≤ M₁) (hR₁5 : 5 ≤ R₁)
    (hV1 : 1 ≤ V_cut) (hV_hi : (V_cut : ℝ) ≤ (X : ℝ) ^ (2 / 15 - (3 / 2) * (17 / 30 - θ') : ℝ))
    (hQ1 : 1 ≤ Q) (hQ_lo : (X : ℝ) ^ (2 / 15 - (3 / 2) * (17 / 30 - θ') : ℝ) / 2 ≤ (Q : ℝ))
    (hQ_hi : (Q : ℝ) ≤ (X : ℝ) ^ (2 / 15 - (3 / 2) * (17 / 30 - θ') : ℝ))
    (hQM : Q ≤ M₁) (hQR : Q ≤ R₁)
    (hK_lo : (X : ℝ) ^ (2 / 5 : ℝ) / 2 ≤ (K_lo : ℝ))
    (hK_hi : (K_hi : ℝ) ≤ (X : ℝ) ^ θ') :
    ∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2),
      (1 / (h : ℝ)) * ‖typeIIBlockZ_t180 χ V_cut M₁ R₁ K_lo K_hi X_num h‖ ≤
      2000 * C₀ * (1 + Real.log (X : ℝ)) ^ 3 *
        (X : ℝ) ^ (1 / 2 - (17 / 30 - θ') / 10 : ℝ) := by
  set η : ℝ := 17 / 30 - θ'
  set ε_div : ℝ := η / 40
  set β_band : ℝ := 1 / 2 - η / 10
  have hη_pos : 0 < η := by dsimp [η]; linarith only [hθ_hi]
  have hη_hi : η ≤ 1 / 3390 := by dsimp [η]; linarith only [hθ_lo]
  have hε_pos : 0 < ε_div := by dsimp [ε_div]; linarith only [hη_pos]
  have hε_le1 : ε_div ≤ 1 := by dsimp [ε_div]; linarith only [hη_hi]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hXnum_pos : 0 < X_num := lt_of_lt_of_le (by positivity) hXnum_lo
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  set L1 : ℝ := 1 + Real.log (X : ℝ)
  have hL1_ge1 : 1 ≤ L1 := by dsimp [L1]; linarith
  have hθ_le1 : θ' ≤ 1 := by linarith only [hθ_hi]
  have hv_le1 : 2 / 15 - (3 / 2) * η ≤ 1 := by linarith only [hη_pos]
  by_cases hMR_le : M₁ * R₁ ≤ K_hi
  · by_cases h4MR_gt : K_lo < 4 * M₁ * R₁
    · have hK_hi_le_X : K_hi ≤ X := by
        have h1 : (K_hi : ℝ) ≤ (X : ℝ) := hK_hi.trans
          ((Real.rpow_le_rpow_of_exponent_le hX1 hθ_le1).trans (by rw [Real.rpow_one]))
        exact_mod_cast h1
      have hM₁_le_X : M₁ ≤ X :=
        (Nat.le_mul_of_pos_right M₁ (by omega : 0 < R₁)).trans (hMR_le.trans hK_hi_le_X)
      have hR₁_le_X : R₁ ≤ X :=
        (Nat.le_mul_of_pos_left R₁ (by omega : 0 < M₁)).trans (hMR_le.trans hK_hi_le_X)
      have hV_le_X : V_cut ≤ X := by
        have h1 : (V_cut : ℝ) ≤ (X : ℝ) := hV_hi.trans
          ((Real.rpow_le_rpow_of_exponent_le hX1 hv_le1).trans (by rw [Real.rpow_one]))
        exact_mod_cast h1
      have hMR_rpow : (M₁ : ℝ) * (R₁ : ℝ) ≤ (X : ℝ) ^ θ' :=
        (by exact_mod_cast hMR_le : (M₁ : ℝ) * (R₁ : ℝ) ≤ (K_hi : ℝ)).trans hK_hi
      have h4MR_rpow : (X : ℝ) ^ (2 / 5 : ℝ) / 2 ≤ 4 * ((M₁ : ℝ) * (R₁ : ℝ)) := by
        have h1 : (K_lo : ℝ) < ((4 * M₁ * R₁ : ℕ) : ℝ) := by exact_mod_cast h4MR_gt
        push_cast at h1
        linarith only [hK_lo, h1]
      have hH₀_pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast hH₀
      let Z := typeIIBlockZ_t180 χ V_cut M₁ R₁ K_lo K_hi X_num
      let η_dual : ℕ → ℂ := fun h ↦
        if h ≤ J2 ∧ Z h ≠ 0 then
          (((H₀ : ℝ) / (h : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ (Z h) / ((‖Z h‖ : ℝ) : ℂ))
        else 0
      have hη_norm : ∀ h ∈ Finset.Ico H₀ (2 * H₀), ‖η_dual h‖ ≤ 1 := by
        intro h hh
        have hh_mem := Finset.mem_Ico.mp hh
        have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (lt_of_lt_of_le hH₀ hh_mem.1)
        dsimp [η_dual]
        split_ifs with hc
        · have hZ_pos : 0 < ‖Z h‖ := norm_pos_iff.mpr hc.2
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_conj,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ_pos, div_self hZ_pos.ne', mul_one,
            abs_of_nonneg (div_nonneg hH₀_pos.le hh_pos.le), div_le_one hh_pos]
          exact_mod_cast hh_mem.1
        · simp
      have hsum_re :
          (∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2), (1 / (h : ℝ)) * ‖Z h‖) =
            (1 / (H₀ : ℝ)) * (∑ h ∈ Finset.Ico H₀ (2 * H₀), η_dual h * Z h).re := by
        rw [Complex.re_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun h hh ↦ ?_
        have hh_mem := Finset.mem_Ico.mp hh
        have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (lt_of_lt_of_le hH₀ hh_mem.1)
        dsimp [η_dual]
        by_cases hhJ : h ≤ J2
        · by_cases hZ : Z h = 0
          · simp [hhJ, hZ]
          · have hZ_pos : 0 < ‖Z h‖ := norm_pos_iff.mpr hZ
            have hmul_conj : starRingEnd ℂ (Z h) * Z h = ((‖Z h‖ ^ 2 : ℝ) : ℂ) := by
              rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
            have hprod : (((H₀ : ℝ) / (h : ℝ) : ℝ) : ℂ) *
                (starRingEnd ℂ (Z h) / ((‖Z h‖ : ℝ) : ℂ)) * Z h =
                ((((H₀ : ℝ) / (h : ℝ)) * ‖Z h‖ : ℝ) : ℂ) := by
              rw [mul_assoc, div_mul_eq_mul_div, hmul_conj]
              have hdiv : (((‖Z h‖ ^ 2 : ℝ) : ℂ) / ((‖Z h‖ : ℝ) : ℂ)) = ((‖Z h‖ : ℝ) : ℂ) := by
                rw [Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hZ_pos.ne')]
              rw [hdiv, ← Complex.ofReal_mul]
            simp only [hhJ, hZ, not_false_eq_true, and_self, ite_true]
            rw [hprod, Complex.ofReal_re]
            field_simp [hH₀_pos.ne', hh_pos.ne']
        · simp [hhJ]
      have hΛ_bound : ∀ {B : ℕ}, B ≤ X → ∀ r ∈ Finset.Ico B (2 * B),
          |χ r * ArithmeticFunction.vonMangoldt r| ≤ L1 := by
        intro B hBX r hr
        have hr_mem := Finset.mem_Ico.mp hr
        have hr_pos : (0 : ℝ) < (r : ℝ) := by
          have : 1 ≤ r := by
            have hB_pos : 0 < B := by omega
            omega
          exact_mod_cast this
        have hr_le : r ≤ 2 * X := le_trans hr_mem.2.le (Nat.mul_le_mul_left 2 hBX)
        have hlogr : Real.log (r : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
          Real.log_le_log hr_pos (by exact_mod_cast hr_le)
        have hlog2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
          Real.log_mul (by norm_num) hX_pos.ne'
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := r)
        have hmul_le := mul_le_of_le_one_left (ArithmeticFunction.vonMangoldt_nonneg (n := r)) (hχ_abs r)
        linarith only [hmul_le, hΛ, hlogr, hlog2, Real.log_two_lt_d9]
      have hlog2_bound : ∀ {B : ℕ}, 1 ≤ B → B ≤ X → 1 + Real.log (2 * (B : ℝ)) ≤ 2 * L1 := by
        intro B hB1 hBX
        have hle : Real.log (2 * (B : ℝ)) ≤ Real.log (2 * (X : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * B))
            (by exact_mod_cast (by omega : 2 * B ≤ 2 * X))
        have hlog2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
          Real.log_mul (by norm_num) hX_pos.ne'
        linarith only [hle, hlog2, Real.log_two_lt_d9, hL1_ge1]
      rcases le_or_gt R₁ M₁ with hRM | hMR
      · have hQ_le_2HR : Q ≤ 2 * H₀ * R₁ := by
          calc Q ≤ R₁ := hQR
            _ = 1 * R₁ := (one_mul R₁).symm
            _ ≤ (2 * H₀) * R₁ := Nat.mul_le_mul_right R₁ (by omega)
        have hdisp := norm_sum_dispersed_typeII_hyperbolic_all_pos_sq_le
          (H₀ := H₀) (M₁ := M₁) (M₂ := 2 * M₁) (R := R₁) (K₁ := K_lo) (K₂ := K_hi) (Q := Q)
          (X := X_num) (B_max := L1)
          (fun m ↦ χ m * vaughanTypeIICoeff V_cut m) η_dual
          (fun r ↦ χ r * ArithmeticFunction.vonMangoldt r)
          hH₀ hM₁5 (by omega : M₁ ≤ 2 * M₁) le_rfl (by omega : 1 ≤ R₁) hQ1 hQ_le_2HR hXnum_pos
          (by linarith only [hL1_ge1]) hη_norm (hΛ_bound hR₁_le_X)
        have hsum_swap :
            ∑ h ∈ Finset.Ico H₀ (2 * H₀), η_dual h * Z h =
              ∑ m ∈ Finset.Ico M₁ (2 * M₁),
                ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                  ∑ h ∈ Finset.Ico H₀ (2 * H₀),
                    ∑ r ∈ (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                      η_dual h * ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                        Andrica.Vendor.e (X_num * (h : ℝ) / ((m * r : ℕ) : ℝ)) := by
          have hstep : ∀ h ∈ Finset.Ico H₀ (2 * H₀),
              η_dual h * Z h =
                ∑ m ∈ Finset.Ico M₁ (2 * M₁),
                  ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                    ∑ r ∈ (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                      η_dual h * ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                        Andrica.Vendor.e (X_num * (h : ℝ) / ((m * r : ℕ) : ℝ)) := by
            intro h _
            dsimp [Z, typeIIBlockZ_t180]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [mul_left_comm, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            ring
          rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← Finset.mul_sum]
        set S_norm : ℝ :=
          ‖∑ m ∈ Finset.Ico M₁ (2 * M₁),
            ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
              ∑ h ∈ Finset.Ico H₀ (2 * H₀),
                ∑ r ∈ (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                  η_dual h * ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                    Andrica.Vendor.e (X_num * (h : ℝ) / ((m * r : ℕ) : ℝ))‖
        have hre_le :
            (∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2), (1 / (h : ℝ)) * ‖Z h‖) ≤
              (1 / (H₀ : ℝ)) * S_norm := by
          rw [hsum_re]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hsum_swap]
          exact Complex.re_le_norm _
        have hA_sum : ∑ m ∈ Finset.Ico M₁ (2 * M₁), (χ m * vaughanTypeIICoeff V_cut m) ^ 2 ≤
            4 * (M₁ : ℝ) * L1 ^ 3 := by
          have hpt : ∑ m ∈ Finset.Ico M₁ (2 * M₁), (χ m * vaughanTypeIICoeff V_cut m) ^ 2 ≤
              ∑ m ∈ Finset.Ico M₁ (2 * M₁), (vaughanTypeIICoeff V_cut m) ^ 2 := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [mul_pow]
            have hχ_sq : (χ m) ^ 2 ≤ 1 := by
              rw [← sq_abs (χ m)]
              exact (pow_le_pow_left₀ (abs_nonneg _) (hχ_abs m) 2).trans_eq (one_pow 2)
            exact mul_le_of_le_one_left (sq_nonneg _) hχ_sq
          have h1 := sum_sq_vaughanTypeIICoeff_Ico_le_pure hV1 (by omega : 1 ≤ M₁)
          have hV_pos : (0 : ℝ) < (V_cut : ℝ) := by exact_mod_cast hV1
          have hlogV : 1 + Real.log (V_cut : ℝ) ≤ L1 := by
            have hle := Real.log_le_log hV_pos (by exact_mod_cast hV_le_X : (V_cut : ℝ) ≤ (X : ℝ))
            linarith only [hle]
          have hlogV_nn : 0 ≤ 1 + Real.log (V_cut : ℝ) := by
            have := Real.log_nonneg (by exact_mod_cast hV1 : (1 : ℝ) ≤ (V_cut : ℝ))
            linarith
          have hcube : (1 + Real.log (V_cut : ℝ)) ^ 3 ≤ L1 ^ 3 := by gcongr
          calc ∑ m ∈ Finset.Ico M₁ (2 * M₁), (χ m * vaughanTypeIICoeff V_cut m) ^ 2
              ≤ ∑ m ∈ Finset.Ico M₁ (2 * M₁), (vaughanTypeIICoeff V_cut m) ^ 2 := hpt
            _ ≤ 4 * (M₁ : ℝ) * (1 + Real.log (V_cut : ℝ)) ^ 3 := h1
            _ ≤ 4 * (M₁ : ℝ) * L1 ^ 3 := by gcongr
        have hcancel :
            (1 / (H₀ : ℝ) ^ 2) *
              ((4 * (H₀ : ℝ) * (R₁ : ℝ) / (Q : ℝ)) *
                (∑ m ∈ Finset.Ico M₁ (2 * M₁), (χ m * vaughanTypeIICoeff V_cut m) ^ 2) * L1 ^ 2 *
                  (8 * ((2 * M₁ - M₁ : ℕ) : ℝ) * (H₀ : ℝ) * (R₁ : ℝ) * (1 + Real.log (2 * (R₁ : ℝ))) +
                    128 * (H₀ : ℝ) * (R₁ : ℝ) * (Q : ℝ) *
                      (32 * (((2 * M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / X_num) +
                        64 * (X_num * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
                        800 * Real.sqrt (X_num * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))))) =
              (4 * (R₁ : ℝ) / (Q : ℝ)) *
                (∑ m ∈ Finset.Ico M₁ (2 * M₁), (χ m * vaughanTypeIICoeff V_cut m) ^ 2) * L1 ^ 2 *
                (8 * (M₁ : ℝ) * (R₁ : ℝ) * (1 + Real.log (2 * (R₁ : ℝ))) +
                  128 * (R₁ : ℝ) * (Q : ℝ) *
                    (32 * (((2 * M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / X_num) +
                      64 * (X_num * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
                      800 * Real.sqrt (X_num * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)))) := by
          have hM_sub : ((2 * M₁ - M₁ : ℕ) : ℝ) = (M₁ : ℝ) := by
            have : 2 * M₁ - M₁ = M₁ := by omega
            rw [this]
          rw [hM_sub]
          field_simp [hH₀_pos.ne']
        have hinner_nn :
            0 ≤ 8 * (M₁ : ℝ) * (R₁ : ℝ) * (1 + Real.log (2 * (R₁ : ℝ))) +
              128 * (R₁ : ℝ) * (Q : ℝ) *
                (32 * (((2 * M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / X_num) +
                  64 * (X_num * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
                  800 * Real.sqrt (X_num * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))) := by
          have : 0 ≤ Real.log (2 * (R₁ : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * R₁))
          positivity
        have hpref :
            (4 * (R₁ : ℝ) / (Q : ℝ)) *
                (∑ m ∈ Finset.Ico M₁ (2 * M₁), (χ m * vaughanTypeIICoeff V_cut m) ^ 2) * L1 ^ 2 ≤
              16 * L1 ^ 5 * ((M₁ : ℝ) * (R₁ : ℝ) / (Q : ℝ)) := by
          have h1 : (4 * (R₁ : ℝ) / (Q : ℝ)) *
                (∑ m ∈ Finset.Ico M₁ (2 * M₁), (χ m * vaughanTypeIICoeff V_cut m) ^ 2) ≤
              (4 * (R₁ : ℝ) / (Q : ℝ)) * (4 * (M₁ : ℝ) * L1 ^ 3) :=
            mul_le_mul_of_nonneg_left hA_sum (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg L1)
          linarith only [h2, show (4 * (R₁ : ℝ) / (Q : ℝ)) * (4 * (M₁ : ℝ) * L1 ^ 3) * L1 ^ 2 =
            16 * L1 ^ 5 * ((M₁ : ℝ) * (R₁ : ℝ) / (Q : ℝ)) by ring]
        have hbr_arith := typeII_arith_bound_t180 hθ_lo hθ_hi (X := X) (Q := Q) (M_in := R₁) (M_out := M₁)
          (X_num := X_num) (L1 := L1) (ε := 0) hX1 hXnum_lo hXnum_hi (by omega) hM₁5 hRM hQ1 hQ_lo hQ_hi
          (by rw [mul_comm]; exact hMR_rpow)
          (by linarith only [h4MR_rpow])
          hL1_ge1 (hlog2_bound (by omega) hR₁_le_X) le_rfl (by linarith only [hθ_hi])
        rw [Real.rpow_zero, mul_one] at hbr_arith
        have hsq_bound : ((1 / (H₀ : ℝ)) * S_norm) ^ 2 ≤
            (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ β_band) ^ 2 := by
          have h1 : ((1 / (H₀ : ℝ)) * S_norm) ^ 2 = (1 / (H₀ : ℝ) ^ 2) * S_norm ^ 2 := by ring
          rw [h1]
          have h2 : (1 / (H₀ : ℝ) ^ 2) * S_norm ^ 2 ≤
              (4 * (R₁ : ℝ) / (Q : ℝ)) *
                (∑ m ∈ Finset.Ico M₁ (2 * M₁), (χ m * vaughanTypeIICoeff V_cut m) ^ 2) * L1 ^ 2 *
                (8 * (M₁ : ℝ) * (R₁ : ℝ) * (1 + Real.log (2 * (R₁ : ℝ))) +
                  128 * (R₁ : ℝ) * (Q : ℝ) *
                    (32 * (((2 * M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / X_num) +
                      64 * (X_num * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
                      800 * Real.sqrt (X_num * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)))) := by
            have hcast2M' : ((2 * M₁ : ℕ) : ℝ) = 2 * (M₁ : ℝ) := by push_cast; ring
            rw [hcast2M'] at hdisp
            rw [← hcancel]
            exact mul_le_mul_of_nonneg_left hdisp (by positivity)
          have h3 : (4 * (R₁ : ℝ) / (Q : ℝ)) *
                (∑ m ∈ Finset.Ico M₁ (2 * M₁), (χ m * vaughanTypeIICoeff V_cut m) ^ 2) * L1 ^ 2 *
                (8 * (M₁ : ℝ) * (R₁ : ℝ) * (1 + Real.log (2 * (R₁ : ℝ))) +
                  128 * (R₁ : ℝ) * (Q : ℝ) *
                    (32 * (((2 * M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / X_num) +
                      64 * (X_num * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
                      800 * Real.sqrt (X_num * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)))) ≤
              16 * L1 ^ 5 * (192544 * L1 * (X : ℝ) ^ (1 - η / 5)) := by
            calc _ ≤ (16 * L1 ^ 5 * ((M₁ : ℝ) * (R₁ : ℝ) / (Q : ℝ))) * _ :=
                  mul_le_mul_of_nonneg_right hpref hinner_nn
              _ = 16 * L1 ^ 5 * (((M₁ : ℝ) * (R₁ : ℝ) / (Q : ℝ)) * _) := by ring
              _ ≤ 16 * L1 ^ 5 * (192544 * L1 * (X : ℝ) ^ (1 - η / 5)) :=
                  mul_le_mul_of_nonneg_left hbr_arith (by positivity)
          have h4 : 16 * L1 ^ 5 * (192544 * L1 * (X : ℝ) ^ (1 - η / 5)) ≤
              (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ β_band) ^ 2 := by
            have hsq_rhs : (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ β_band) ^ 2 =
                4000000 * C₀ ^ 2 * (L1 ^ 6 * (X : ℝ) ^ (1 - η / 5)) := by
              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, rpow_sq_eq_t180 hX_pos.le,
                show 2 * β_band = 1 - η / 5 by dsimp [β_band]; ring]
              norm_num; ring
            have hC0_sq : 1 ≤ C₀ ^ 2 := one_le_pow₀ hC₀
            have hL6X_nn : 0 ≤ L1 ^ 6 * (X : ℝ) ^ (1 - η / 5) := by positivity
            have hring : 16 * L1 ^ 5 * (192544 * L1 * (X : ℝ) ^ (1 - η / 5)) =
                3080704 * (L1 ^ 6 * (X : ℝ) ^ (1 - η / 5)) := by ring
            have hcmp : 3080704 * (L1 ^ 6 * (X : ℝ) ^ (1 - η / 5)) ≤
                4000000 * C₀ ^ 2 * (L1 ^ 6 * (X : ℝ) ^ (1 - η / 5)) := by
              nlinarith only [hC0_sq, hL6X_nn]
            rw [hsq_rhs, hring]
            exact hcmp
          exact h2.trans (h3.trans h4)
        have hnorm_bound : (1 / (H₀ : ℝ)) * S_norm ≤ 2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ β_band :=
          (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq_bound
        exact hre_le.trans hnorm_bound
      · have hQ_le_2HM : Q ≤ 2 * H₀ * M₁ := by
          calc Q ≤ M₁ := hQM
            _ = 1 * M₁ := (one_mul M₁).symm
            _ ≤ (2 * H₀) * M₁ := Nat.mul_le_mul_right M₁ (by omega)
        set B_max : ℝ := 2 * C₀ * (X : ℝ) ^ ε_div
        have hM₁_le_rpow : (M₁ : ℝ) ≤ (X : ℝ) ^ (θ' / 2) := by
          have hsq1 : (M₁ : ℝ) ^ 2 ≤ (M₁ : ℝ) * (R₁ : ℝ) := by
            have : (M₁ : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hMR.le
            nlinarith only [this, show (0 : ℝ) ≤ (M₁ : ℝ) by positivity]
          have hsq2 : (M₁ : ℝ) ^ 2 ≤ ((X : ℝ) ^ (θ' / 2)) ^ 2 := by
            rw [rpow_sq_eq_t180 hX_pos.le, show 2 * (θ' / 2) = θ' by ring]
            exact hsq1.trans hMR_rpow
          exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq2
        have hβ_bound : ∀ m ∈ Finset.Ico M₁ (2 * M₁), |χ m * vaughanTypeIICoeff V_cut m| ≤ B_max := by
          intro m hm
          have hm_mem := Finset.mem_Ico.mp hm
          have hm1 : 1 ≤ m := by omega
          have hm_le_2X : (m : ℝ) ≤ 2 * (X : ℝ) := by
            have hm_le : (m : ℝ) ≤ 2 * (M₁ : ℝ) := by exact_mod_cast hm_mem.2.le
            have hM₁_X : (M₁ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hM₁_le_X
            linarith only [hm_le, hM₁_X]
          have hm_rpow : (m : ℝ) ^ ε_div ≤ (2 : ℝ) ^ ε_div * (X : ℝ) ^ ε_div := by
            have h1 : (m : ℝ) ^ ε_div ≤ (2 * (X : ℝ)) ^ ε_div :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le_2X hε_pos.le
            rwa [Real.mul_rpow (by norm_num) hX_pos.le] at h1
          have h2_le : (2 : ℝ) ^ ε_div ≤ 2 := by
            simpa using Real.rpow_le_rpow_of_exponent_le
              (by norm_num : (1 : ℝ) ≤ 2) hε_le1
          have hdiv_m : |χ m * vaughanTypeIICoeff V_cut m| ≤ C₀ * (m : ℝ) ^ ε_div := by
            rw [abs_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_abs m)).trans
              ((abs_vaughanTypeIICoeff_le_card_divisors_t180 V_cut m).trans (hdiv_le m hm1))
          have hX2_nn : 0 ≤ (X : ℝ) ^ ε_div := Real.rpow_nonneg hX_pos.le _
          have hmul : C₀ * (m : ℝ) ^ ε_div ≤ 2 * C₀ * (X : ℝ) ^ ε_div := by
            calc C₀ * (m : ℝ) ^ ε_div
                ≤ C₀ * ((2 : ℝ) ^ ε_div * (X : ℝ) ^ ε_div) :=
                  mul_le_mul_of_nonneg_left hm_rpow (by linarith only [hC₀])
              _ ≤ C₀ * (2 * (X : ℝ) ^ ε_div) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2_le hX2_nn)
                    (by linarith only [hC₀])
              _ = 2 * C₀ * (X : ℝ) ^ ε_div := by ring
          exact hdiv_m.trans hmul
        have hdisp := norm_sum_dispersed_typeII_hyperbolic_all_pos_sq_le
          (H₀ := H₀) (M₁ := R₁) (M₂ := 2 * R₁) (R := M₁) (K₁ := K_lo) (K₂ := K_hi) (Q := Q)
          (X := X_num) (B_max := B_max)
          (fun r ↦ χ r * ArithmeticFunction.vonMangoldt r) η_dual
          (fun m ↦ χ m * vaughanTypeIICoeff V_cut m)
          hH₀ hR₁5 (by omega : R₁ ≤ 2 * R₁) le_rfl (by omega : 1 ≤ M₁) hQ1 hQ_le_2HM hXnum_pos
          (by dsimp [B_max]; positivity) hη_norm hβ_bound
        have hsum_swap :
            ∑ h ∈ Finset.Ico H₀ (2 * H₀), η_dual h * Z h =
              ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                  ∑ h ∈ Finset.Ico H₀ (2 * H₀),
                    ∑ m ∈ (Finset.Ico M₁ (2 * M₁)).filter (fun m ↦ K_lo < r * m ∧ r * m ≤ K_hi),
                      η_dual h * ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                        Andrica.Vendor.e (X_num * (h : ℝ) / ((r * m : ℕ) : ℝ)) := by
          have hstep : ∀ h ∈ Finset.Ico H₀ (2 * H₀),
              η_dual h * Z h =
                ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                  ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                    ∑ m ∈ (Finset.Ico M₁ (2 * M₁)).filter (fun m ↦ K_lo < r * m ∧ r * m ≤ K_hi),
                      η_dual h * ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                        Andrica.Vendor.e (X_num * (h : ℝ) / ((r * m : ℕ) : ℝ)) := by
            intro h _
            dsimp [Z, typeIIBlockZ_t180]
            have hswap_inner :
                (∑ m ∈ Finset.Ico M₁ (2 * M₁),
                  ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                    ∑ r ∈ (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                      ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                        Andrica.Vendor.e (X_num * (h : ℝ) / ((m * r : ℕ) : ℝ))) =
                  ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                    ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                      ∑ m ∈ (Finset.Ico M₁ (2 * M₁)).filter (fun m ↦ K_lo < r * m ∧ r * m ≤ K_hi),
                        ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                          Andrica.Vendor.e (X_num * (h : ℝ) / ((r * m : ℕ) : ℝ)) := by
              have h1 :
                  (∑ m ∈ Finset.Ico M₁ (2 * M₁),
                    ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                      ∑ r ∈ (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                        ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                          Andrica.Vendor.e (X_num * (h : ℝ) / ((m * r : ℕ) : ℝ))) =
                    ∑ m ∈ Finset.Ico M₁ (2 * M₁), ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                      if K_lo < m * r ∧ m * r ≤ K_hi then
                        ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                          ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                          Andrica.Vendor.e (X_num * (h : ℝ) / ((m * r : ℕ) : ℝ))
                      else 0 := by
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                split_ifs <;> ring
              have h2 :
                  (∑ r ∈ Finset.Ico R₁ (2 * R₁),
                    ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                      ∑ m ∈ (Finset.Ico M₁ (2 * M₁)).filter (fun m ↦ K_lo < r * m ∧ r * m ≤ K_hi),
                        ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                          Andrica.Vendor.e (X_num * (h : ℝ) / ((r * m : ℕ) : ℝ))) =
                    ∑ r ∈ Finset.Ico R₁ (2 * R₁), ∑ m ∈ Finset.Ico M₁ (2 * M₁),
                      if K_lo < m * r ∧ m * r ≤ K_hi then
                        ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                          ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                          Andrica.Vendor.e (X_num * (h : ℝ) / ((m * r : ℕ) : ℝ))
                      else 0 := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [mul_comm m r]
                split_ifs <;> ring
              rw [h1, h2, Finset.sum_comm]
            rw [hswap_inner, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [mul_left_comm, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            ring
          rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.mul_sum]
        set S_norm : ℝ :=
          ‖∑ r ∈ Finset.Ico R₁ (2 * R₁),
            ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
              ∑ h ∈ Finset.Ico H₀ (2 * H₀),
                ∑ m ∈ (Finset.Ico M₁ (2 * M₁)).filter (fun m ↦ K_lo < r * m ∧ r * m ≤ K_hi),
                  η_dual h * ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                    Andrica.Vendor.e (X_num * (h : ℝ) / ((r * m : ℕ) : ℝ))‖
        have hre_le :
            (∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2), (1 / (h : ℝ)) * ‖Z h‖) ≤
              (1 / (H₀ : ℝ)) * S_norm := by
          rw [hsum_re]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hsum_swap]
          exact Complex.re_le_norm _
        have hA_sum : ∑ r ∈ Finset.Ico R₁ (2 * R₁), (χ r * ArithmeticFunction.vonMangoldt r) ^ 2 ≤
            (R₁ : ℝ) * L1 ^ 2 := by
          have h1 : ∑ r ∈ Finset.Ico R₁ (2 * R₁), (χ r * ArithmeticFunction.vonMangoldt r) ^ 2 ≤
              ∑ _r ∈ Finset.Ico R₁ (2 * R₁), L1 ^ 2 := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hr_abs := hΛ_bound hR₁_le_X r hr
            rw [← sq_abs (χ r * ArithmeticFunction.vonMangoldt r)]
            exact pow_le_pow_left₀ (abs_nonneg _) hr_abs 2
          refine h1.trans_eq ?_
          rw [Finset.sum_const, Nat.card_Ico, show 2 * R₁ - R₁ = R₁ by omega, nsmul_eq_mul]
        have hcancel :
            (1 / (H₀ : ℝ) ^ 2) *
              ((4 * (H₀ : ℝ) * (M₁ : ℝ) / (Q : ℝ)) *
                (∑ r ∈ Finset.Ico R₁ (2 * R₁), (χ r * ArithmeticFunction.vonMangoldt r) ^ 2) * B_max ^ 2 *
                  (8 * ((2 * R₁ - R₁ : ℕ) : ℝ) * (H₀ : ℝ) * (M₁ : ℝ) * (1 + Real.log (2 * (M₁ : ℝ))) +
                    128 * (H₀ : ℝ) * (M₁ : ℝ) * (Q : ℝ) *
                      (32 * (((2 * R₁ : ℝ) ^ 2 * (M₁ : ℝ) ^ 2) / X_num) +
                        64 * (X_num * (Q : ℝ) / ((R₁ : ℝ) ^ 2 * (M₁ : ℝ) ^ 2)) +
                        800 * Real.sqrt (X_num * (Q : ℝ) / ((R₁ : ℝ) * (M₁ : ℝ) ^ 2))))) =
              (4 * (M₁ : ℝ) / (Q : ℝ)) *
                (∑ r ∈ Finset.Ico R₁ (2 * R₁), (χ r * ArithmeticFunction.vonMangoldt r) ^ 2) * B_max ^ 2 *
                (8 * (R₁ : ℝ) * (M₁ : ℝ) * (1 + Real.log (2 * (M₁ : ℝ))) +
                  128 * (M₁ : ℝ) * (Q : ℝ) *
                    (32 * (((2 * R₁ : ℝ) ^ 2 * (M₁ : ℝ) ^ 2) / X_num) +
                      64 * (X_num * (Q : ℝ) / ((R₁ : ℝ) ^ 2 * (M₁ : ℝ) ^ 2)) +
                      800 * Real.sqrt (X_num * (Q : ℝ) / ((R₁ : ℝ) * (M₁ : ℝ) ^ 2)))) := by
          have hR_sub : ((2 * R₁ - R₁ : ℕ) : ℝ) = (R₁ : ℝ) := by
            have : 2 * R₁ - R₁ = R₁ := by omega
            rw [this]
          rw [hR_sub]
          field_simp [hH₀_pos.ne']
        have hinner_nn :
            0 ≤ 8 * (R₁ : ℝ) * (M₁ : ℝ) * (1 + Real.log (2 * (M₁ : ℝ))) +
              128 * (M₁ : ℝ) * (Q : ℝ) *
                (32 * (((2 * R₁ : ℝ) ^ 2 * (M₁ : ℝ) ^ 2) / X_num) +
                  64 * (X_num * (Q : ℝ) / ((R₁ : ℝ) ^ 2 * (M₁ : ℝ) ^ 2)) +
                  800 * Real.sqrt (X_num * (Q : ℝ) / ((R₁ : ℝ) * (M₁ : ℝ) ^ 2))) := by
          have : 0 ≤ Real.log (2 * (M₁ : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * M₁))
          positivity
        have hB_max_sq : B_max ^ 2 = 4 * C₀ ^ 2 * (X : ℝ) ^ (2 * ε_div) := by
          dsimp [B_max]
          rw [mul_pow, mul_pow, rpow_sq_eq_t180 hX_pos.le]
          ring
        have hpref :
            (4 * (M₁ : ℝ) / (Q : ℝ)) *
                (∑ r ∈ Finset.Ico R₁ (2 * R₁), (χ r * ArithmeticFunction.vonMangoldt r) ^ 2) * B_max ^ 2 ≤
              16 * C₀ ^ 2 * L1 ^ 2 * (X : ℝ) ^ (2 * ε_div) * ((R₁ : ℝ) * (M₁ : ℝ) / (Q : ℝ)) := by
          have h1 : (4 * (M₁ : ℝ) / (Q : ℝ)) *
                (∑ r ∈ Finset.Ico R₁ (2 * R₁), (χ r * ArithmeticFunction.vonMangoldt r) ^ 2) ≤
              (4 * (M₁ : ℝ) / (Q : ℝ)) * ((R₁ : ℝ) * L1 ^ 2) :=
            mul_le_mul_of_nonneg_left hA_sum (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg B_max)
          rw [hB_max_sq] at h2 ⊢
          linarith only [h2, show (4 * (M₁ : ℝ) / (Q : ℝ)) * ((R₁ : ℝ) * L1 ^ 2) *
              (4 * C₀ ^ 2 * (X : ℝ) ^ (2 * ε_div)) =
            16 * C₀ ^ 2 * L1 ^ 2 * (X : ℝ) ^ (2 * ε_div) * ((R₁ : ℝ) * (M₁ : ℝ) / (Q : ℝ)) by ring]
        have h2ε_eq : 2 * ε_div = η / 20 := by dsimp [ε_div]; ring
        have hbr_arith := typeII_arith_bound_t180 hθ_lo hθ_hi (X := X) (Q := Q) (M_in := M₁) (M_out := R₁)
          (X_num := X_num) (L1 := L1) (ε := 2 * ε_div) hX1 hXnum_lo hXnum_hi (by omega) hR₁5 hMR.le
          hQ1 hQ_lo hQ_hi hMR_rpow h4MR_rpow hL1_ge1 (hlog2_bound (by omega) hM₁_le_X)
          (by positivity) (by rw [h2ε_eq])
        have hsq_bound : ((1 / (H₀ : ℝ)) * S_norm) ^ 2 ≤
            (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ β_band) ^ 2 := by
          have h1 : ((1 / (H₀ : ℝ)) * S_norm) ^ 2 = (1 / (H₀ : ℝ) ^ 2) * S_norm ^ 2 := by ring
          rw [h1]
          have h2 : (1 / (H₀ : ℝ) ^ 2) * S_norm ^ 2 ≤
              (4 * (M₁ : ℝ) / (Q : ℝ)) *
                (∑ r ∈ Finset.Ico R₁ (2 * R₁), (χ r * ArithmeticFunction.vonMangoldt r) ^ 2) * B_max ^ 2 *
                (8 * (R₁ : ℝ) * (M₁ : ℝ) * (1 + Real.log (2 * (M₁ : ℝ))) +
                  128 * (M₁ : ℝ) * (Q : ℝ) *
                    (32 * (((2 * R₁ : ℝ) ^ 2 * (M₁ : ℝ) ^ 2) / X_num) +
                      64 * (X_num * (Q : ℝ) / ((R₁ : ℝ) ^ 2 * (M₁ : ℝ) ^ 2)) +
                      800 * Real.sqrt (X_num * (Q : ℝ) / ((R₁ : ℝ) * (M₁ : ℝ) ^ 2)))) := by
            have hcast2R : ((2 * R₁ : ℕ) : ℝ) = 2 * (R₁ : ℝ) := by push_cast; ring
            rw [hcast2R] at hdisp
            rw [← hcancel]
            exact mul_le_mul_of_nonneg_left hdisp (by positivity)
          have h3 : (4 * (M₁ : ℝ) / (Q : ℝ)) *
                (∑ r ∈ Finset.Ico R₁ (2 * R₁), (χ r * ArithmeticFunction.vonMangoldt r) ^ 2) * B_max ^ 2 *
                (8 * (R₁ : ℝ) * (M₁ : ℝ) * (1 + Real.log (2 * (M₁ : ℝ))) +
                  128 * (M₁ : ℝ) * (Q : ℝ) *
                    (32 * (((2 * R₁ : ℝ) ^ 2 * (M₁ : ℝ) ^ 2) / X_num) +
                      64 * (X_num * (Q : ℝ) / ((R₁ : ℝ) ^ 2 * (M₁ : ℝ) ^ 2)) +
                      800 * Real.sqrt (X_num * (Q : ℝ) / ((R₁ : ℝ) * (M₁ : ℝ) ^ 2)))) ≤
              16 * C₀ ^ 2 * L1 ^ 2 * (192544 * L1 * (X : ℝ) ^ (1 - η / 5)) := by
            calc _ ≤ (16 * C₀ ^ 2 * L1 ^ 2 * (X : ℝ) ^ (2 * ε_div) *
                    ((R₁ : ℝ) * (M₁ : ℝ) / (Q : ℝ))) * _ :=
                  mul_le_mul_of_nonneg_right hpref hinner_nn
              _ = 16 * C₀ ^ 2 * L1 ^ 2 *
                    (((R₁ : ℝ) * (M₁ : ℝ) / (Q : ℝ)) * _ * (X : ℝ) ^ (2 * ε_div)) := by ring
              _ ≤ 16 * C₀ ^ 2 * L1 ^ 2 * (192544 * L1 * (X : ℝ) ^ (1 - η / 5)) :=
                  mul_le_mul_of_nonneg_left hbr_arith (by positivity)
          have h4 : 16 * C₀ ^ 2 * L1 ^ 2 * (192544 * L1 * (X : ℝ) ^ (1 - η / 5)) ≤
              (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ β_band) ^ 2 := by
            have hsq_rhs : (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ β_band) ^ 2 =
                4000000 * C₀ ^ 2 * (L1 ^ 6 * (X : ℝ) ^ (1 - η / 5)) := by
              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, rpow_sq_eq_t180 hX_pos.le,
                show 2 * β_band = 1 - η / 5 by dsimp [β_band]; ring]
              norm_num; ring
            have hL3_le_6 : L1 ^ 3 ≤ L1 ^ 6 := pow_le_pow_right₀ hL1_ge1 (by omega)
            have hring : 16 * C₀ ^ 2 * L1 ^ 2 * (192544 * L1 * (X : ℝ) ^ (1 - η / 5)) =
                3080704 * (C₀ ^ 2 * (X : ℝ) ^ (1 - η / 5)) * L1 ^ 3 := by ring
            have hcmp1 : 3080704 * (C₀ ^ 2 * (X : ℝ) ^ (1 - η / 5)) * L1 ^ 3 ≤
                3080704 * (C₀ ^ 2 * (X : ℝ) ^ (1 - η / 5)) * L1 ^ 6 :=
              mul_le_mul_of_nonneg_left hL3_le_6 (by positivity)
            have hL6_nn : 0 ≤ C₀ ^ 2 * (L1 ^ 6 * (X : ℝ) ^ (1 - η / 5)) := by positivity
            rw [hsq_rhs, hring]
            linarith only [hcmp1, hL6_nn]
          exact h2.trans (h3.trans h4)
        have hnorm_bound : (1 / (H₀ : ℝ)) * S_norm ≤ 2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ β_band :=
          (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq_bound
        exact hre_le.trans hnorm_bound
    · have h4MR_le : 4 * M₁ * R₁ ≤ K_lo := le_of_not_gt h4MR_gt
      have hZ_zero : ∀ h : ℕ, typeIIBlockZ_t180 χ V_cut M₁ R₁ K_lo K_hi X_num h = 0 := by
        intro h
        unfold typeIIBlockZ_t180
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hm2 : m < 2 * M₁ := (Finset.mem_Ico.mp hm).2
        have hemp : (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro r hr hP
          have hr2 : r < 2 * R₁ := (Finset.mem_Ico.mp hr).2
          have hmr : m * r < 4 * M₁ * R₁ := by nlinarith only [hm2, hr2]
          omega
        rw [hemp, Finset.sum_empty, mul_zero]
      have hsum0 : ∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2),
          (1 / (h : ℝ)) * ‖typeIIBlockZ_t180 χ V_cut M₁ R₁ K_lo K_hi X_num h‖ = 0 :=
        Finset.sum_eq_zero fun h _ ↦ by rw [hZ_zero h, norm_zero, mul_zero]
      rw [hsum0]
      have hC₀_nn : 0 ≤ C₀ := by linarith only [hC₀]
      positivity
  · have hK_lt : K_hi < M₁ * R₁ := lt_of_not_ge hMR_le
    have hZ_zero : ∀ h : ℕ, typeIIBlockZ_t180 χ V_cut M₁ R₁ K_lo K_hi X_num h = 0 := by
      intro h
      unfold typeIIBlockZ_t180
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm1 : M₁ ≤ m := (Finset.mem_Ico.mp hm).1
      have hemp : (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r hr hP
        have hr1 : R₁ ≤ r := (Finset.mem_Ico.mp hr).1
        have hmr : K_hi < m * r := lt_of_lt_of_le hK_lt (Nat.mul_le_mul hm1 hr1)
        omega
      rw [hemp, Finset.sum_empty, mul_zero]
    have hsum0 : ∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2),
        (1 / (h : ℝ)) * ‖typeIIBlockZ_t180 χ V_cut M₁ R₁ K_lo K_hi X_num h‖ = 0 :=
      Finset.sum_eq_zero fun h _ ↦ by rw [hZ_zero h, norm_zero, mul_zero]
    rw [hsum0]
    have hC₀_nn : 0 ≤ C₀ := by linarith only [hC₀]
    positivity

private lemma sum_inv_norm_band_exp_le_t180
    {θ' : ℝ} (hθ_lo : 64 / 113 ≤ θ') (hθ_hi : θ' < 17 / 30)
    {χ : ℕ → ℝ} (hχ_mul : ∀ a b : ℕ, χ (a * b) = χ a * χ b) (hχ_abs : ∀ n : ℕ, |χ n| ≤ 1)
    (hTypeI : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      24 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
      (∀ b ∈ Finset.Ico D B, 0 ≤ w b) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B,
          ((w b * χ b : ℝ) : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)))
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hdiv_le : ∀ m : ℕ, 1 ≤ m →
      (m.divisors.card : ℝ) ≤ C₀ * (m : ℝ) ^ ((17 / 30 - θ') / 40 : ℝ))
    {X K_lo K_hi : ℕ} {X_num : ℝ}
    (hX : (2 : ℝ) ^ (200000 : ℝ) ≤ (X : ℝ))
    (hXnum_lo : (X : ℝ) / 4 ≤ X_num) (hXnum_hi : X_num ≤ (X : ℝ))
    (hK_lo_lo : (X : ℝ) ^ (2 / 5 : ℝ) / 2 ≤ (K_lo : ℝ))
    (hK_hi : (K_hi : ℝ) ≤ (X : ℝ) ^ θ') (_hK_lt : K_lo < K_hi) :
    let J := Nat.floor ((X : ℝ) ^ (1 / 15 - (3 / 4) * (17 / 30 - θ') : ℝ))
    ∑ h ∈ Finset.Icc 1 (2 * J),
      (1 / (h : ℝ)) *
        ‖∑ k ∈ Finset.Ioc K_lo K_hi,
          ((χ k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * X_num) / (k : ℝ))‖ ≤
      26000000 * C₀ * (1 + Real.log (X : ℝ)) ^ 6 *
        (X : ℝ) ^ (1 / 2 - (17 / 30 - θ') / 10 : ℝ) := by
  set η : ℝ := 17 / 30 - θ'
  set j : ℝ := 1 / 15 - (3 / 4) * η
  set v : ℝ := 2 / 15 - (3 / 2) * η
  set β_band : ℝ := 1 / 2 - η / 10
  have hη_pos : 0 < η := by dsimp [η]; linarith only [hθ_hi]
  have hη_hi : η ≤ 1 / 3390 := by dsimp [η]; linarith only [hθ_lo]
  obtain ⟨hX2, _, hJ_rpow, hV_rpow, hdiff, _⟩ := rpow_bounds_of_two_pow_200000_t180 hX hθ_lo hθ_hi
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX1]
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  set J : ℕ := Nat.floor ((X : ℝ) ^ j)
  set V_cut : ℕ := Nat.floor ((X : ℝ) ^ v)
  set Q : ℕ := V_cut
  have hJ_bd := floor_bounds_of_ge_t180 (by linarith only [hJ_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ j)
  have hJ_ge2 : 2 ≤ J := by
    have h1 : (2 : ℝ) ≤ (J : ℝ) := by dsimp [J]; linarith only [hJ_bd.1, hJ_rpow]
    exact_mod_cast h1
  have hV_bd := floor_bounds_of_ge_t180 (by linarith only [hV_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ v)
  have hV_ge4 : 4 ≤ V_cut := by
    have h1 : (4 : ℝ) ≤ (V_cut : ℝ) := by dsimp [V_cut]; linarith only [hV_bd.1, hV_rpow]
    exact_mod_cast h1
  have hV_lt_K_lo : V_cut < K_lo := by
    have hv_nn : 0 ≤ v := by dsimp [v]; linarith only [hη_hi]
    have hV_le_K : (V_cut : ℝ) < (K_lo : ℝ) := by
      have h1 : (X : ℝ) ^ v * 4 ≤ (X : ℝ) ^ (2 / 5 : ℝ) := by
        have ha : (X : ℝ) ^ v * 4 ≤ (X : ℝ) ^ v * (X : ℝ) ^ (2 / 5 - 2 * v) :=
          mul_le_mul_of_nonneg_left (le_trans (by norm_num) hdiff) (Real.rpow_nonneg hX_pos.le _)
        have hb : (X : ℝ) ^ v * (X : ℝ) ^ (2 / 5 - 2 * v) = (X : ℝ) ^ (2 / 5 - v) := by
          rw [← Real.rpow_add hX_pos, show v + (2 / 5 - 2 * v) = 2 / 5 - v by ring]
        have hc : (X : ℝ) ^ (2 / 5 - v) ≤ (X : ℝ) ^ (2 / 5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hv_nn])
        linarith only [ha, hb, hc]
      linarith only [hV_bd.2, hK_lo_lo, h1, hV_rpow]
    exact_mod_cast hV_le_K
  set S_band : Finset ℕ := Finset.Ioc K_lo K_hi
  set L1 : ℝ := 1 + Real.log (X : ℝ)
  have hL1_ge1 : 1 ≤ L1 := by dsimp [L1]; linarith
  have hv_split : ∀ h ∈ Finset.Icc 1 (2 * J),
      ‖∑ k ∈ S_band, ((χ k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
        Andrica.Vendor.e (((h : ℝ) * X_num) / (k : ℝ))‖ ≤
      ‖∑ k ∈ S_band, ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
          (((χ k * (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * X_num) / (k : ℝ)))‖ +
      ‖∑ k ∈ S_band, ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
          ((χ k * vaughanTypeICoeff V_cut mb.1 : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * X_num) / (k : ℝ))‖ +
      ‖∑ k ∈ S_band, ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
          ((χ k * (vaughanTypeIICoeff V_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * X_num) / (k : ℝ))‖ := by
    intro h _
    set y : ℝ := (h : ℝ) * X_num
    have hv_sum :
        (∑ k ∈ S_band, ((χ k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
          Andrica.Vendor.e (y / (k : ℝ))) =
          (∑ k ∈ S_band,
            ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
              (((χ k * (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
                Andrica.Vendor.e (y / (k : ℝ)))) -
          (∑ k ∈ S_band,
            ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
              ((χ k * vaughanTypeICoeff V_cut mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))) -
          (∑ k ∈ S_band,
            ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
              ((χ k * (vaughanTypeIICoeff V_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) : ℝ) : ℂ) *
                Andrica.Vendor.e (y / (k : ℝ))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_gt : V_cut < k := lt_trans hV_lt_K_lo (Finset.mem_Ioc.mp hk).1
      have hk_v := vaughan_vonMangoldt_eq (by omega : 1 ≤ V_cut) hk_gt
      have hk_C : ((χ k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) =
          ((∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
            χ k * (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) -
          ((∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
            χ k * vaughanTypeICoeff V_cut mb.1 : ℝ) : ℂ) -
          ((∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
            χ k * (vaughanTypeIICoeff V_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) : ℝ) : ℂ) := by
        rw [hk_v]
        simp_rw [mul_sub, Finset.mul_sum, mul_assoc]
        push_cast
        rfl
      rw [hk_C]
      simp_rw [sub_mul, Complex.ofReal_sum, Finset.sum_mul]
    rw [hv_sum]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hj_le1 : j ≤ 1 := by dsimp [j]; linarith only [hη_pos]
  have hharm : ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) ≤ 4 * L1 := by
    have h1 := sum_inv_Icc_one_le_t180 (by omega : 1 ≤ 2 * J)
    have hJ_le_X : 2 * J ≤ 2 * X := by
      have h1' : (J : ℝ) ≤ (X : ℝ) := hJ_bd.2.trans
        ((Real.rpow_le_rpow_of_exponent_le hX1 hj_le1).trans (by rw [Real.rpow_one]))
      have : J ≤ X := by exact_mod_cast h1'
      omega
    have h2 : Real.log ((2 * J : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * J)) (by exact_mod_cast hJ_le_X)
    have hlog2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
      Real.log_mul (by norm_num) hX_pos.ne'
    have h1' : ∑ h ∈ Finset.Icc 1 (2 * J), (1 : ℝ) / (h : ℝ) ≤ 3 + Real.log ((2 * J : ℕ) : ℝ) := h1
    linarith only [h1', h2, hlog2, Real.log_two_lt_d9, hL1_ge1]
  have hy_bounds : ∀ h ∈ Finset.Icc 1 (2 * J),
      (X : ℝ) / 4 ≤ (h : ℝ) * X_num ∧ (h : ℝ) * X_num ≤ 2 * (X : ℝ) ^ (1 + j) := by
    intro h hh
    have hh_mem := Finset.mem_Icc.mp hh
    have hy_lo : (X : ℝ) / 4 ≤ (h : ℝ) * X_num := by
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_mem.1
      nlinarith only [hh1, hX_pos, hXnum_lo]
    have hy_hi : (h : ℝ) * X_num ≤ 2 * (X : ℝ) ^ (1 + j) := by
      have hh2 : (h : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast hh_mem.2
      have h1 : (h : ℝ) * X_num ≤ (2 * (X : ℝ) ^ j) * (X : ℝ) :=
        mul_le_mul (hh2.trans (by linarith only [hJ_bd.2])) hXnum_hi
          (lt_of_lt_of_le (by positivity) hXnum_lo).le (by positivity)
      have h2 : (2 * (X : ℝ) ^ j) * (X : ℝ) = 2 * (X : ℝ) ^ (1 + j) := by
        rw [mul_assoc, show (X : ℝ) ^ j * (X : ℝ) =
            (X : ℝ) ^ j * (X : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hX_pos, add_comm j 1]
      exact h1.trans h2.le
    exact ⟨hy_lo, hy_hi⟩
  have hI1_sum :
      ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
        ‖∑ k ∈ S_band, ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
          (((χ k * (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * X_num) / (k : ℝ)))‖ ≤
        12800000 * L1 ^ 3 * (X : ℝ) ^ β_band := by
    have hpt : ∀ h ∈ Finset.Icc 1 (2 * J),
        ‖∑ k ∈ S_band, ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
          (((χ k * (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * X_num) / (k : ℝ)))‖ ≤
          3200000 * L1 ^ 2 * (X : ℝ) ^ β_band := by
      intro h hh
      rcases hy_bounds h hh with ⟨hy_lo, hy_hi⟩
      exact norm_sum_I_one_band_le_t180 hθ_lo hθ_hi hχ_mul hχ_abs hTypeI
        hX2 hdiff hK_hi hK_lo_lo hV_bd.2 (by omega) hy_lo hy_hi
    calc ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) * _
        ≤ ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) * (3200000 * L1 ^ 2 * (X : ℝ) ^ β_band) :=
          Finset.sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_left (hpt h hh) (by positivity)
      _ = (∑ h ∈ Finset.Icc 1 (2 * J), 1 / (h : ℝ)) * (3200000 * L1 ^ 2 * (X : ℝ) ^ β_band) := by
          rw [← Finset.sum_mul]
      _ ≤ (4 * L1) * (3200000 * L1 ^ 2 * (X : ℝ) ^ β_band) :=
          mul_le_mul_of_nonneg_right hharm (by positivity)
      _ = 12800000 * L1 ^ 3 * (X : ℝ) ^ β_band := by ring
  have hI2_sum :
      ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
        ‖∑ k ∈ S_band, ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
          ((χ k * vaughanTypeICoeff V_cut mb.1 : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * X_num) / (k : ℝ))‖ ≤
        12800000 * L1 ^ 3 * (X : ℝ) ^ β_band := by
    have hpt : ∀ h ∈ Finset.Icc 1 (2 * J),
        ‖∑ k ∈ S_band, ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
          ((χ k * vaughanTypeICoeff V_cut mb.1 : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * X_num) / (k : ℝ))‖ ≤
          3200000 * L1 ^ 2 * (X : ℝ) ^ β_band := by
      intro h hh
      rcases hy_bounds h hh with ⟨hy_lo, hy_hi⟩
      exact norm_sum_I_two_band_le_t180 hθ_lo hθ_hi hχ_mul hχ_abs hTypeI
        hX2 hdiff hK_hi hK_lo_lo hV_bd.2 (by omega) hy_lo hy_hi
    calc ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) * _
        ≤ ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) * (3200000 * L1 ^ 2 * (X : ℝ) ^ β_band) :=
          Finset.sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_left (hpt h hh) (by positivity)
      _ = (∑ h ∈ Finset.Icc 1 (2 * J), 1 / (h : ℝ)) * (3200000 * L1 ^ 2 * (X : ℝ) ^ β_band) := by
          rw [← Finset.sum_mul]
      _ ≤ (4 * L1) * (3200000 * L1 ^ 2 * (X : ℝ) ^ β_band) :=
          mul_le_mul_of_nonneg_right hharm (by positivity)
      _ = 12800000 * L1 ^ 3 * (X : ℝ) ^ β_band := by ring
  have hII_sum :
      ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
        ‖∑ k ∈ S_band, ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
          ((χ k * (vaughanTypeIICoeff V_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * X_num) / (k : ℝ))‖ ≤
        16000 * C₀ * L1 ^ 6 * (X : ℝ) ^ β_band := by
    set A₀ : ℕ := V_cut + 1
    set L_K : ℕ := Nat.log 2 K_hi + 1
    set L_H : ℕ := Nat.log 2 (2 * J) + 1
    set M_top : ℕ := 2 ^ L_K * A₀
    have hK_lt_Mtop : K_hi < M_top := by
      have h1 : K_hi < 2 ^ L_K := Nat.lt_pow_succ_log_self (by norm_num) K_hi
      have h2 : 2 ^ L_K ≤ 2 ^ L_K * A₀ := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hbij : ∀ h : ℕ,
        (∑ k ∈ S_band,
          ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
            ((χ k * (vaughanTypeIICoeff V_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) : ℝ) : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * X_num) / (k : ℝ))) =
          ∑ m ∈ Finset.Ico A₀ M_top,
            ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
              ∑ r ∈ (Finset.Ico A₀ M_top).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                  Andrica.Vendor.e (X_num * (h : ℝ) / ((m * r : ℕ) : ℝ)) := by
      intro h
      have hrhs_pull :
          (∑ m ∈ Finset.Ico A₀ M_top,
            ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
              ∑ r ∈ (Finset.Ico A₀ M_top).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                  Andrica.Vendor.e (X_num * (h : ℝ) / ((m * r : ℕ) : ℝ))) =
          ∑ m ∈ Finset.Ico A₀ M_top,
            ∑ r ∈ (Finset.Ico A₀ M_top).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
              ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                (((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                  Andrica.Vendor.e (X_num * (h : ℝ) / ((m * r : ℕ) : ℝ))) :=
        Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
      rw [hrhs_pull, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij'
        (fun x _ ↦ ⟨x.2.1, x.2.2⟩)
        (fun z _ ↦ ⟨z.1 * z.2, (z.1, z.2)⟩)
        (fun x hx ↦ ?_)
        (fun z hz ↦ ?_)
        (fun x hx ↦ ?_)
        (fun z hz ↦ ?_)
        (fun x hx ↦ ?_)
      · simp only [Finset.mem_sigma, S_band, Finset.mem_Ioc, Finset.mem_filter,
          Nat.mem_divisorsAntidiagonal] at hx
        rcases hx with ⟨⟨hK, hS_k⟩, ⟨hmul, _⟩, hV_1, hV_2⟩
        have hm_le_k : x.2.1 ≤ x.1 := by rw [← hmul]; exact Nat.le_mul_of_pos_right _ (by omega)
        have hr_le_k : x.2.2 ≤ x.1 := by rw [← hmul]; exact Nat.le_mul_of_pos_left _ (by omega)
        have hK_lt' : K_lo < x.2.1 * x.2.2 := by rw [hmul]; exact hK
        have hS_le : x.2.1 * x.2.2 ≤ K_hi := by rw [hmul]; exact hS_k
        simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter]
        exact ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, hK_lt', hS_le⟩⟩
      · simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter] at hz
        rcases hz with ⟨⟨hmA, _⟩, ⟨⟨hrA, _⟩, hK_lt', hS_le⟩⟩
        have hne : z.1 * z.2 ≠ 0 := by omega
        simp only [Finset.mem_sigma, S_band, Finset.mem_Ioc, Finset.mem_filter,
          Nat.mem_divisorsAntidiagonal]
        exact ⟨⟨hK_lt', hS_le⟩, ⟨by simp [hne], by omega, by omega⟩⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
        ext <;> simp [hx.2.1.1]
      · simp
      · simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
        have hmul : x.2.1 * x.2.2 = x.1 := hx.2.1.1
        rw [← hmul, hχ_mul x.2.1 x.2.2]
        push_cast
        rw [mul_comm (h : ℝ) X_num]
        ring
    have hsplit_mr : ∀ h : ℕ,
        ‖∑ k ∈ S_band, ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
          ((χ k * (vaughanTypeIICoeff V_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * X_num) / (k : ℝ))‖ ≤
          ∑ a ∈ Finset.range L_K, ∑ b ∈ Finset.range L_K,
            ‖typeIIBlockZ_t180 χ V_cut (2 ^ a * A₀) (2 ^ b * A₀) K_lo K_hi X_num h‖ := by
      intro h
      rw [hbij h]
      let f_mr : ℕ → ℕ → ℂ := fun m r ↦
        if K_lo < m * r ∧ m * r ≤ K_hi then
          ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
            (((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
              Andrica.Vendor.e (X_num * (h : ℝ) / ((m * r : ℕ) : ℝ)))
        else 0
      have hrewrite :
          (∑ m ∈ Finset.Ico A₀ M_top,
            ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
              ∑ r ∈ (Finset.Ico A₀ M_top).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                  Andrica.Vendor.e (X_num * (h : ℝ) / ((m * r : ℕ) : ℝ))) =
            ∑ m ∈ Finset.Ico A₀ (2 ^ L_K * A₀), ∑ r ∈ Finset.Ico A₀ (2 ^ L_K * A₀), f_mr m r := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_filter]
      rw [hrewrite, sum_Ico_pure_dyadic_complex_t180 A₀ L_K
        (fun m ↦ ∑ r ∈ Finset.Ico A₀ (2 ^ L_K * A₀), f_mr m r)]
      have hinner : ∀ a ∈ Finset.range L_K,
          (∑ m ∈ Finset.Ico (2 ^ a * A₀) (2 ^ (a + 1) * A₀),
            ∑ r ∈ Finset.Ico A₀ (2 ^ L_K * A₀), f_mr m r) =
            ∑ b ∈ Finset.range L_K,
              typeIIBlockZ_t180 χ V_cut (2 ^ a * A₀) (2 ^ b * A₀) K_lo K_hi X_num h := by
        intro a _
        have h1 : ∀ m : ℕ,
            (∑ r ∈ Finset.Ico A₀ (2 ^ L_K * A₀), f_mr m r) =
              ∑ b ∈ Finset.range L_K,
                ∑ r ∈ Finset.Ico (2 ^ b * A₀) (2 ^ (b + 1) * A₀), f_mr m r :=
          fun m ↦ sum_Ico_pure_dyadic_complex_t180 A₀ L_K (f_mr m)
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        unfold typeIIBlockZ_t180
        rw [show 2 * (2 ^ a * A₀) = 2 ^ (a + 1) * A₀ by ring]
        rw [show 2 * (2 ^ b * A₀) = 2 ^ (b + 1) * A₀ by ring]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_congr rfl hinner]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)
    have h2J_lt : 2 * J < 2 ^ L_H * 1 := by
      rw [mul_one]
      exact Nat.lt_pow_succ_log_self (by norm_num) (2 * J)
    have hIcc_H : Finset.Icc 1 (2 * J) = (Finset.Ico 1 (2 ^ L_H * 1)).filter (· ≤ 2 * J) := by
      ext h
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico]
      omega
    have hstep_h :
        ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
          ‖∑ k ∈ S_band, ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
            ((χ k * (vaughanTypeIICoeff V_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) : ℝ) : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * X_num) / (k : ℝ))‖ ≤
          ∑ a ∈ Finset.range L_K, ∑ b ∈ Finset.range L_K, ∑ c ∈ Finset.range L_H,
            ∑ h ∈ (Finset.Ico (2 ^ c) (2 * 2 ^ c)).filter (· ≤ 2 * J),
              (1 / (h : ℝ)) *
                ‖typeIIBlockZ_t180 χ V_cut (2 ^ a * A₀) (2 ^ b * A₀) K_lo K_hi X_num h‖ := by
      have h1 :
          ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
            ‖∑ k ∈ S_band, ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
              ((χ k * (vaughanTypeIICoeff V_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) : ℝ) : ℂ) *
                Andrica.Vendor.e (((h : ℝ) * X_num) / (k : ℝ))‖ ≤
            ∑ h ∈ Finset.Icc 1 (2 * J),
              ∑ a ∈ Finset.range L_K, ∑ b ∈ Finset.range L_K,
                (1 / (h : ℝ)) *
                  ‖typeIIBlockZ_t180 χ V_cut (2 ^ a * A₀) (2 ^ b * A₀) K_lo K_hi X_num h‖ := by
        refine Finset.sum_le_sum fun h _ ↦ ?_
        have hm := mul_le_mul_of_nonneg_left (hsplit_mr h) (by positivity : 0 ≤ (1 / (h : ℝ)))
        simp_rw [Finset.mul_sum] at hm
        exact hm
      refine h1.trans_eq ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hIcc_H, Finset.sum_filter, sum_Ico_pure_dyadic_real_t180 1 L_H]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [mul_one, show 2 ^ (c + 1) = 2 * 2 ^ c by ring, Finset.sum_filter]
    have hblock_all : ∀ a ∈ Finset.range L_K, ∀ b ∈ Finset.range L_K, ∀ c ∈ Finset.range L_H,
        ∑ h ∈ (Finset.Ico (2 ^ c) (2 * 2 ^ c)).filter (· ≤ 2 * J),
          (1 / (h : ℝ)) *
            ‖typeIIBlockZ_t180 χ V_cut (2 ^ a * A₀) (2 ^ b * A₀) K_lo K_hi X_num h‖ ≤
          2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ β_band := by
      intro a _ b _ c _
      set M₁ : ℕ := 2 ^ a * A₀
      set R₁ : ℕ := 2 ^ b * A₀
      set H₀ : ℕ := 2 ^ c
      have hH₀ : 1 ≤ H₀ := Nat.one_le_pow c 2 (by norm_num)
      have hA_le_M : A₀ ≤ M₁ := Nat.le_mul_of_pos_left A₀ (Nat.one_le_pow a 2 (by norm_num))
      have hA_le_R : A₀ ≤ R₁ := Nat.le_mul_of_pos_left A₀ (Nat.one_le_pow b 2 (by norm_num))
      have hM₁5 : 5 ≤ M₁ := by omega
      have hR₁5 : 5 ≤ R₁ := by omega
      have hQM : Q ≤ M₁ := by dsimp [Q, A₀] at hA_le_M ⊢; omega
      have hQR : Q ≤ R₁ := by dsimp [Q, A₀] at hA_le_R ⊢; omega
      exact norm_sum_typeII_block_t180 hθ_lo hθ_hi χ hχ_abs hC₀ hdiv_le hX1 hXnum_lo hXnum_hi
        hH₀ hM₁5 hR₁5 (by omega) hV_bd.2 (by omega) hV_bd.1 hV_bd.2 hQM hQR hK_lo_lo hK_hi
    have hθ_le1 : θ' ≤ 1 := by linarith only [hθ_hi]
    have hK_le_2X : K_hi ≤ 2 * X := by
      have h1 : (K_hi : ℝ) ≤ (X : ℝ) := hK_hi.trans
        ((Real.rpow_le_rpow_of_exponent_le hX1 hθ_le1).trans (by rw [Real.rpow_one]))
      have hK_le_X : K_hi ≤ X := by exact_mod_cast h1
      omega
    have hJ_le_X : J ≤ X := by
      have h1 : (J : ℝ) ≤ (X : ℝ) := hJ_bd.2.trans
        ((Real.rpow_le_rpow_of_exponent_le hX1 hj_le1).trans (by rw [Real.rpow_one]))
      exact_mod_cast h1
    have hLK_le : (L_K : ℝ) ≤ 2 * L1 := by
      have hlog_mono : Nat.log 2 K_hi ≤ Nat.log 2 (2 * X) := Nat.log_mono_right hK_le_2X
      have hlog_2X : Nat.log 2 (2 * X) = Nat.log 2 X + 1 := by
        rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
      have hnat : L_K ≤ Nat.log 2 X + 2 := by dsimp [L_K]; omega
      have hR : (L_K : ℝ) ≤ (Nat.log 2 X : ℝ) + 2 := by exact_mod_cast hnat
      have hnat_log := nat_log_two_le_two_mul_log_t180 (by omega : 1 ≤ X)
      linarith only [hR, hnat_log]
    have hLH_le : (L_H : ℝ) ≤ 2 * L1 := by
      have hlog_mono : Nat.log 2 (2 * J) ≤ Nat.log 2 (2 * X) :=
        Nat.log_mono_right (by omega : 2 * J ≤ 2 * X)
      have hlog_2X : Nat.log 2 (2 * X) = Nat.log 2 X + 1 := by
        rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
      have hnat : L_H ≤ Nat.log 2 X + 2 := by dsimp [L_H]; omega
      have hR : (L_H : ℝ) ≤ (Nat.log 2 X : ℝ) + 2 := by exact_mod_cast hnat
      have hnat_log := nat_log_two_le_two_mul_log_t180 (by omega : 1 ≤ X)
      linarith only [hR, hnat_log]
    have hsum_blocks :
        (∑ a ∈ Finset.range L_K, ∑ b ∈ Finset.range L_K, ∑ c ∈ Finset.range L_H,
          ∑ h ∈ (Finset.Ico (2 ^ c) (2 * 2 ^ c)).filter (· ≤ 2 * J),
            (1 / (h : ℝ)) *
              ‖typeIIBlockZ_t180 χ V_cut (2 ^ a * A₀) (2 ^ b * A₀) K_lo K_hi X_num h‖) ≤
          (L_K : ℝ) * (L_K : ℝ) * (L_H : ℝ) * (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ β_band) := by
      have h1 :
          (∑ a ∈ Finset.range L_K, ∑ b ∈ Finset.range L_K, ∑ c ∈ Finset.range L_H,
            ∑ h ∈ (Finset.Ico (2 ^ c) (2 * 2 ^ c)).filter (· ≤ 2 * J),
              (1 / (h : ℝ)) *
                ‖typeIIBlockZ_t180 χ V_cut (2 ^ a * A₀) (2 ^ b * A₀) K_lo K_hi X_num h‖) ≤
            ∑ _a ∈ Finset.range L_K, ∑ _b ∈ Finset.range L_K, ∑ _c ∈ Finset.range L_H,
              (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ β_band) :=
        Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ Finset.sum_le_sum fun c hc ↦
          hblock_all a ha b hb c hc
      refine h1.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have hfinal_blocks :
        (L_K : ℝ) * (L_K : ℝ) * (L_H : ℝ) * (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ β_band) ≤
          16000 * C₀ * L1 ^ 6 * (X : ℝ) ^ β_band := by
      have hmul : (L_K : ℝ) * (L_K : ℝ) * (L_H : ℝ) ≤ (2 * L1) * (2 * L1) * (2 * L1) :=
        mul_le_mul (mul_le_mul hLK_le hLK_le (Nat.cast_nonneg _) (by positivity))
          hLH_le (Nat.cast_nonneg _) (by positivity)
      have hC₀_nn : 0 ≤ C₀ := by linarith only [hC₀]
      calc (L_K : ℝ) * (L_K : ℝ) * (L_H : ℝ) * (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ β_band)
          ≤ ((2 * L1) * (2 * L1) * (2 * L1)) * (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ β_band) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = 16000 * C₀ * L1 ^ 6 * (X : ℝ) ^ β_band := by ring
    exact hstep_h.trans (hsum_blocks.trans hfinal_blocks)
  have hsum_le :
      ∑ h ∈ Finset.Icc 1 (2 * J),
        (1 / (h : ℝ)) *
          ‖∑ k ∈ S_band,
            ((χ k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * X_num) / (k : ℝ))‖ ≤
        12800000 * L1 ^ 3 * (X : ℝ) ^ β_band +
        12800000 * L1 ^ 3 * (X : ℝ) ^ β_band +
        16000 * C₀ * L1 ^ 6 * (X : ℝ) ^ β_band := by
    have h1 :
        ∑ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) *
            ‖∑ k ∈ S_band,
              ((χ k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                Andrica.Vendor.e (((h : ℝ) * X_num) / (k : ℝ))‖ ≤
          ∑ h ∈ Finset.Icc 1 (2 * J),
            ((1 / (h : ℝ)) *
              ‖∑ k ∈ S_band, ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
                (((χ k * (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
                  Andrica.Vendor.e (((h : ℝ) * X_num) / (k : ℝ)))‖ +
             (1 / (h : ℝ)) *
              ‖∑ k ∈ S_band, ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
                ((χ k * vaughanTypeICoeff V_cut mb.1 : ℝ) : ℂ) *
                  Andrica.Vendor.e (((h : ℝ) * X_num) / (k : ℝ))‖ +
             (1 / (h : ℝ)) *
              ‖∑ k ∈ S_band, ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
                ((χ k * (vaughanTypeIICoeff V_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) : ℝ) : ℂ) *
                  Andrica.Vendor.e (((h : ℝ) * X_num) / (k : ℝ))‖) := by
      refine Finset.sum_le_sum fun h hh ↦ ?_
      have hsp := mul_le_mul_of_nonneg_left (hv_split h hh) (by positivity : 0 ≤ (1 / (h : ℝ)))
      linarith only [hsp]
    simp_rw [Finset.sum_add_distrib] at h1
    exact h1.trans (add_le_add (add_le_add hI1_sum hI2_sum) hII_sum)
  have hL3_le_6 : L1 ^ 3 ≤ L1 ^ 6 := pow_le_pow_right₀ hL1_ge1 (by omega)
  have hL6X_nn : 0 ≤ L1 ^ 6 * (X : ℝ) ^ β_band := by positivity
  have h1_le_C₀L6 : 12800000 * L1 ^ 3 * (X : ℝ) ^ β_band +
      12800000 * L1 ^ 3 * (X : ℝ) ^ β_band ≤
      25600000 * C₀ * L1 ^ 6 * (X : ℝ) ^ β_band := by
    have h1 : 12800000 * L1 ^ 3 * (X : ℝ) ^ β_band +
        12800000 * L1 ^ 3 * (X : ℝ) ^ β_band =
        25600000 * (L1 ^ 3 * (X : ℝ) ^ β_band) := by ring
    have h2 : L1 ^ 3 * (X : ℝ) ^ β_band ≤ L1 ^ 6 * (X : ℝ) ^ β_band := by gcongr
    have h3 : 25600000 * (L1 ^ 6 * (X : ℝ) ^ β_band) ≤
        25600000 * C₀ * L1 ^ 6 * (X : ℝ) ^ β_band := by
      nlinarith only [hC₀, hL6X_nn]
    linarith only [h1, h2, h3]
  have hCL6X_nn : 0 ≤ C₀ * L1 ^ 6 * (X : ℝ) ^ β_band := by positivity
  linarith only [hsum_le, h1_le_C₀L6, hCL6X_nn]

private lemma chiFourReal_abs_le_one_t180 (n : ℕ) : |chiFourReal n| ≤ 1 := by
  unfold chiFourReal
  split_ifs <;> norm_num

private lemma abs_sum_vonMangoldt_shifted_Icc_le_three_mul_t180
    (_X K : ℕ) (X_num α_shift : ℝ) :
    |∑ k ∈ Finset.Icc 2 K,
      ArithmeticFunction.vonMangoldt k *
        (Int.fract (X_num / (k : ℝ) + α_shift) - 1 / 2)| ≤
      3 * (K : ℝ) := by
  have h1 :
      |∑ k ∈ Finset.Icc 2 K,
        ArithmeticFunction.vonMangoldt k *
          (Int.fract (X_num / (k : ℝ) + α_shift) - 1 / 2)| ≤
        ∑ k ∈ Finset.Icc 2 K, (1 / 2 : ℝ) * ArithmeticFunction.vonMangoldt k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hfr0 : 0 ≤ Int.fract (X_num / (k : ℝ) + α_shift) := Int.fract_nonneg _
    have hfr1 : Int.fract (X_num / (k : ℝ) + α_shift) < 1 := Int.fract_lt_one _
    have hfr_abs : |Int.fract (X_num / (k : ℝ) + α_shift) - 1 / 2| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_comm]
    exact mul_le_mul_of_nonneg_right hfr_abs ArithmeticFunction.vonMangoldt_nonneg
  rw [← Finset.mul_sum] at h1
  have h2 := sum_vonMangoldt_Icc_two_le_t180 K
  linarith only [h1, h2]

private lemma abs_sum_chiFourReal_vonMangoldt_shifted_Icc_le_three_mul_t180
    (X K : ℕ) (α_shift : ℝ) :
    |∑ k ∈ Finset.Icc 2 K,
      chiFourReal k * ArithmeticFunction.vonMangoldt k *
        (Int.fract (((X : ℝ) / 4) / (k : ℝ) + α_shift) - 1 / 2)| ≤
      3 * (K : ℝ) := by
  have h1 :
      |∑ k ∈ Finset.Icc 2 K,
        chiFourReal k * ArithmeticFunction.vonMangoldt k *
          (Int.fract (((X : ℝ) / 4) / (k : ℝ) + α_shift) - 1 / 2)| ≤
        ∑ k ∈ Finset.Icc 2 K, (1 / 2 : ℝ) * ArithmeticFunction.vonMangoldt k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hfr0 : 0 ≤ Int.fract (((X : ℝ) / 4) / (k : ℝ) + α_shift) := Int.fract_nonneg _
    have hfr1 : Int.fract (((X : ℝ) / 4) / (k : ℝ) + α_shift) < 1 := Int.fract_lt_one _
    have hfr_abs : |Int.fract (((X : ℝ) / 4) / (k : ℝ) + α_shift) - 1 / 2| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc |chiFourReal k| * ArithmeticFunction.vonMangoldt k *
          |Int.fract (((X : ℝ) / 4) / (k : ℝ) + α_shift) - 1 / 2|
        ≤ ArithmeticFunction.vonMangoldt k * (1 / 2 : ℝ) := by
          refine mul_le_mul
            (mul_le_of_le_one_left (ArithmeticFunction.vonMangoldt_nonneg (n := k))
              (chiFourReal_abs_le_one_t180 k))
            hfr_abs (abs_nonneg _) (ArithmeticFunction.vonMangoldt_nonneg (n := k))
      _ = (1 / 2 : ℝ) * ArithmeticFunction.vonMangoldt k := by ring
  rw [← Finset.mul_sum] at h1
  have h2 := sum_vonMangoldt_Icc_two_le_t180 K
  linarith only [h1, h2]

private lemma hTypeI_one_t180 : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
    24 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
    (∀ b ∈ Finset.Ico D B, 0 ≤ w b) → 0 ≤ w B →
    (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
    ‖∑ b ∈ Finset.Ico D B,
        ((w b * (1 : ℝ) : ℝ) : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
      200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)) := by
  intro D B y w hD hDB hB2 hy0 hw_nn hwB hw_mono
  have h1 := norm_sum_typeI_weyl_one_sixth_all_pos_le w (by omega : 5 ≤ D) hDB hB2 hy0
    hw_nn hwB hw_mono
  simp_rw [mul_one]
  have hbr_nn : 0 ≤ (D : ℝ) ^ 2 / y := by positivity
  have hbr2_nn : 0 ≤ y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have h2 : 2 * w B * (8 * ((D : ℝ) ^ 2 / y) + 4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)) ≤
      200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)) := by
    have hlin : 2 * (8 * ((D : ℝ) ^ 2 / y) + 4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)) ≤
        200000 * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)) := by
      linarith only [hbr_nn, hbr2_nn]
    calc 2 * w B * (8 * ((D : ℝ) ^ 2 / y) + 4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ))
        = w B * (2 * (8 * ((D : ℝ) ^ 2 / y) + 4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ))) := by ring
      _ ≤ w B * (200000 * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hlin hwB
      _ = 200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)) := by ring
  exact h1.trans h2

/-- **T180.2 (Optimal `1`-Step Weyl `∀ θ < 17 / 30` Shifted Von Mangoldt Sawtooth Cancellation)**:
For every `θ < 17 / 30`, there exist `0 < β < 1 / 2` and `C > 0` bounding the phase-shifted von Mangoldt
sawtooth sum up to `K ≤ X ^ θ` by `C * X ^ β` uniformly in `α_shift : ℝ`. -/
theorem exists_abs_sum_vonMangoldt_fract_lt_seventeen_thirtieths {θ : ℝ} (hθ : θ < 17 / 30) :
    ∃ β C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < C ∧ ∀ (X K : ℕ) (α_shift : ℝ),
      1 ≤ X → (K : ℝ) ≤ (X : ℝ) ^ θ →
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k *
            (Int.fract ((X : ℝ) / (k : ℝ) + α_shift) - 1 / 2)| ≤
          C * (X : ℝ) ^ β := by
  set θ' : ℝ := max (64 / 113 : ℝ) ((θ + 17 / 30) / 2)
  have hθ_le : θ ≤ θ' := le_trans (by linarith only [hθ]) (le_max_right _ _)
  have hθ_lo : 64 / 113 ≤ θ' := le_max_left _ _
  have hθ_hi : θ' < 17 / 30 := max_lt (by norm_num) (by linarith only [hθ])
  set η : ℝ := 17 / 30 - θ'
  set j : ℝ := 1 / 15 - (3 / 4) * η
  set ε_div : ℝ := η / 40
  set ε_log : ℝ := η / 120
  set β_band : ℝ := 1 / 2 - η / 10
  set β : ℝ := 1 / 2 - η / 20
  have hη_pos : 0 < η := by dsimp [η]; linarith only [hθ_hi]
  have hη_hi : η ≤ 1 / 3390 := by dsimp [η]; linarith only [hθ_lo]
  have hε_div_pos : 0 < ε_div := by dsimp [ε_div]; linarith only [hη_pos]
  have hε_log_pos : 0 < ε_log := by dsimp [ε_log]; linarith only [hη_pos]
  have hε_log_le1 : ε_log ≤ 1 := by dsimp [ε_log]; linarith only [hη_hi]
  have hβ_pos : 0 < β := by dsimp [β]; linarith only [hη_hi]
  have hβ_lt : β < 1 / 2 := by dsimp [β]; linarith only [hη_pos]
  obtain ⟨C₀, hC₀, hdiv_le⟩ := card_divisors_le_const_mul_rpow_of_pos hε_div_pos
  set X₀ : ℝ := (2 : ℝ) ^ (200000 : ℝ)
  set C_band : ℝ := 2400 + 31200000000 * C₀ * (1 / ε_log) ^ 6
  set C : ℝ := max (3 * X₀ ^ (θ' - β)) (3 + C_band)
  refine ⟨β, C, hβ_pos, hβ_lt, lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun X K α_shift hX1_nat hK_le_θ ↦ ?_⟩
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1_nat
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX1]
  have hK_le : (K : ℝ) ≤ (X : ℝ) ^ θ' :=
    hK_le_θ.trans (Real.rpow_le_rpow_of_exponent_le hX1 hθ_le)
  have hXβ_nn : 0 ≤ (X : ℝ) ^ β := Real.rpow_nonneg hX_pos.le _
  by_cases hX_big : X₀ ≤ (X : ℝ)
  · obtain ⟨_, _, hJ_rpow, _, _, hK_rpow⟩ :=
      rpow_bounds_of_two_pow_200000_t180 hX_big hθ_lo hθ_hi
    set K_lo : ℕ := Nat.floor ((X : ℝ) ^ (2 / 5 : ℝ))
    have hK_lo_bd := floor_bounds_of_ge_t180 (by linarith only [hK_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ))
    have hK_lo_ge2 : 2 ≤ K_lo := by
      have : (2 : ℝ) ≤ (K_lo : ℝ) := by linarith only [hK_lo_bd.1, hK_rpow]
      exact_mod_cast this
    have h25_le_β : (2 / 5 : ℝ) ≤ β := by dsimp [β]; linarith only [hη_hi]
    have h_pre_le : (K_lo : ℝ) ≤ (X : ℝ) ^ β :=
      hK_lo_bd.2.trans (Real.rpow_le_rpow_of_exponent_le hX1 h25_le_β)
    by_cases hK_split : K ≤ K_lo
    · have h1 := abs_sum_vonMangoldt_shifted_Icc_le_three_mul_t180 X K (X : ℝ) α_shift
      have hK_le_Klo : (K : ℝ) ≤ (K_lo : ℝ) := by exact_mod_cast hK_split
      have hC_ge : 3 ≤ C := le_trans (by linarith only [show 0 ≤ C_band by positivity]) (le_max_right _ _)
      calc |∑ k ∈ Finset.Icc 2 K,
            ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ) + α_shift) - 1 / 2)|
          ≤ 3 * (K : ℝ) := h1
        _ ≤ 3 * (K_lo : ℝ) := by linarith only [hK_le_Klo]
        _ ≤ 3 * (X : ℝ) ^ β := by linarith only [h_pre_le]
        _ ≤ C * (X : ℝ) ^ β := mul_le_mul_of_nonneg_right hC_ge hXβ_nn
    · have hK_lt : K_lo < K := lt_of_not_ge hK_split
      have hsplit_set : Finset.Icc 2 K = Finset.Icc 2 K_lo ∪ Finset.Ioc K_lo K := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        omega
      have hdisj : Disjoint (Finset.Icc 2 K_lo) (Finset.Ioc K_lo K) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2
        omega
      rw [hsplit_set, Finset.sum_union hdisj]
      have hlo_bd : |∑ k ∈ Finset.Icc 2 K_lo,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ) + α_shift) - 1 / 2)| ≤
          3 * (X : ℝ) ^ β := by
        have h1 := abs_sum_vonMangoldt_shifted_Icc_le_three_mul_t180 X K_lo (X : ℝ) α_shift
        linarith only [h1, h_pre_le]
      set S_band : Finset ℕ := Finset.Ioc K_lo K
      let f : ℕ → ℝ := fun k ↦ (X : ℝ) / (k : ℝ) + α_shift
      set J : ℕ := Nat.floor ((X : ℝ) ^ j)
      have hJ_bd := floor_bounds_of_ge_t180 (by linarith only [hJ_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ j)
      have hJ_ge2 : 2 ≤ J := by
        have h1 : (2 : ℝ) ≤ (J : ℝ) := by dsimp [J]; linarith only [hJ_bd.1, hJ_rpow]
        exact_mod_cast h1
      have hsaw := abs_sum_mul_fract_sub_half_le_trig_sum S_band
        ArithmeticFunction.vonMangoldt
        (fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg) f hJ_ge2
      have herr : 200 * ((∑ k ∈ S_band, ArithmeticFunction.vonMangoldt k) / (J : ℝ)) ≤
          2400 * (X : ℝ) ^ β := by
        have hsub : S_band ⊆ Finset.Icc 2 K := by
          intro k hk
          simp only [S_band, Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢
          omega
        have hsumΛ : ∑ k ∈ S_band, ArithmeticFunction.vonMangoldt k ≤ 6 * (K : ℝ) := by
          calc ∑ k ∈ S_band, ArithmeticFunction.vonMangoldt k
              ≤ ∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
            _ ≤ 6 * (K : ℝ) := sum_vonMangoldt_Icc_two_le_t180 K
        have hS_6 : ∑ k ∈ S_band, ArithmeticFunction.vonMangoldt k ≤ 6 * (X : ℝ) ^ θ' := by
          linarith only [hsumΛ, hK_le]
        have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
        have hdiv : (∑ k ∈ S_band, ArithmeticFunction.vonMangoldt k) / (J : ℝ) ≤
            (6 * (X : ℝ) ^ θ') / ((X : ℝ) ^ j / 2) :=
          (div_le_div_of_nonneg_right hS_6 hJ_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hJ_bd.1)
        have hEq : (6 * (X : ℝ) ^ θ') / ((X : ℝ) ^ j / 2) = 12 * (X : ℝ) ^ (θ' - j) := by
          rw [show (6 * (X : ℝ) ^ θ') / ((X : ℝ) ^ j / 2) =
              12 * ((X : ℝ) ^ θ' / (X : ℝ) ^ j) by ring,
            ← Real.rpow_sub hX_pos]
        have hexp_saw : θ' - j ≤ β := by
          dsimp [j, β, η]
          linarith only [hθ_hi]
        have hpow : (X : ℝ) ^ (θ' - j) ≤ (X : ℝ) ^ β :=
          Real.rpow_le_rpow_of_exponent_le hX1 hexp_saw
        linarith only [hdiv, hEq, hpow]
      have hband_one := sum_inv_norm_band_exp_le_t180 hθ_lo hθ_hi
        (χ := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ by ring) (fun _ ↦ by norm_num) hTypeI_one_t180
        hC₀ hdiv_le hX_big (by linarith only [hX_pos]) le_rfl hK_lo_bd.1 hK_le hK_lt
      have hpull : ∀ h : ℕ,
          ‖∑ k ∈ S_band, (ArithmeticFunction.vonMangoldt k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖ =
            ‖∑ k ∈ S_band, ((1 * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * (X : ℝ)) / (k : ℝ))‖ := by
        intro h
        have heq :
            (∑ k ∈ S_band, (ArithmeticFunction.vonMangoldt k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)) =
              Andrica.Vendor.e ((h : ℝ) * α_shift) *
                ∑ k ∈ S_band, ((1 * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                  Andrica.Vendor.e (((h : ℝ) * (X : ℝ)) / (k : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have harg : (h : ℝ) * f k = (h : ℝ) * α_shift + ((h : ℝ) * (X : ℝ)) / (k : ℝ) := by
            dsimp [f]; ring
          rw [harg, Andrica.Vendor.e_add, one_mul]
          ring
        rw [heq, norm_mul, Andrica.Vendor.norm_e, one_mul]
      set L1 : ℝ := 1 + Real.log (X : ℝ)
      have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
      have hL1_6_le : L1 ^ 6 ≤ (1 / ε_log) ^ 6 * (X : ℝ) ^ (6 * ε_log) := by
        have hlog := one_add_log_le_rpow_of_pos_t180 hε_log_pos hε_log_le1 hX1
        have h6 : L1 ^ 6 ≤ ((1 / ε_log) * (X : ℝ) ^ ε_log) ^ 6 := by
          change (1 + Real.log (X : ℝ)) ^ 6 ≤ _
          gcongr
        have hpow : ((1 / ε_log) * (X : ℝ) ^ ε_log) ^ 6 =
            (1 / ε_log) ^ 6 * (X : ℝ) ^ (6 * ε_log) := by
          rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ ε_log), ← Real.rpow_mul hX_pos.le]
          push_cast
          ring_nf
        linarith only [h6, hpow]
      have hprod_exp : (X : ℝ) ^ (6 * ε_log) * (X : ℝ) ^ β_band = (X : ℝ) ^ β := by
        rw [← Real.rpow_add hX_pos, show 6 * ε_log + β_band = β by dsimp [ε_log, β_band, β]; ring]
      have hC₀_nn : 0 ≤ C₀ := by linarith only [hC₀]
      have htrig :
          1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) *
              ‖∑ k ∈ S_band, (ArithmeticFunction.vonMangoldt k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖ ≤
            (C_band - 2400) * (X : ℝ) ^ β := by
        have hrew :
            (∑ h ∈ Finset.Icc 1 (2 * J),
              (1 / (h : ℝ)) *
                ‖∑ k ∈ S_band, (ArithmeticFunction.vonMangoldt k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖) =
              ∑ h ∈ Finset.Icc 1 (2 * J),
                (1 / (h : ℝ)) *
                  ‖∑ k ∈ S_band, ((1 * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                    Andrica.Vendor.e (((h : ℝ) * (X : ℝ)) / (k : ℝ))‖ := by
          refine Finset.sum_congr rfl fun h _ ↦ by rw [hpull h]
        rw [hrew]
        calc 1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
              (1 / (h : ℝ)) *
                ‖∑ k ∈ S_band, ((1 * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                  Andrica.Vendor.e (((h : ℝ) * (X : ℝ)) / (k : ℝ))‖
            ≤ 1200 * (26000000 * C₀ * L1 ^ 6 * (X : ℝ) ^ β_band) := by
              exact mul_le_mul_of_nonneg_left hband_one (by norm_num)
          _ = 31200000000 * C₀ * L1 ^ 6 * (X : ℝ) ^ β_band := by ring
          _ ≤ 31200000000 * C₀ * ((1 / ε_log) ^ 6 * (X : ℝ) ^ (6 * ε_log)) * (X : ℝ) ^ β_band := by
              gcongr
          _ = 31200000000 * C₀ * (1 / ε_log) ^ 6 * ((X : ℝ) ^ (6 * ε_log) * (X : ℝ) ^ β_band) := by ring
          _ = 31200000000 * C₀ * (1 / ε_log) ^ 6 * (X : ℝ) ^ β := by rw [hprod_exp]
          _ = (C_band - 2400) * (X : ℝ) ^ β := by dsimp [C_band]; ring
      have hband_bd :
          |∑ k ∈ S_band, ArithmeticFunction.vonMangoldt k * (Int.fract (f k) - 1 / 2)| ≤
            C_band * (X : ℝ) ^ β := by
        have h1 := hsaw.trans (add_le_add herr htrig)
        linarith only [h1]
      calc |∑ k ∈ Finset.Icc 2 K_lo,
              ArithmeticFunction.vonMangoldt k *
                (Int.fract ((X : ℝ) / (k : ℝ) + α_shift) - 1 / 2) +
            ∑ k ∈ Finset.Ioc K_lo K,
              ArithmeticFunction.vonMangoldt k *
                (Int.fract ((X : ℝ) / (k : ℝ) + α_shift) - 1 / 2)|
          ≤ |∑ k ∈ Finset.Icc 2 K_lo,
              ArithmeticFunction.vonMangoldt k *
                (Int.fract ((X : ℝ) / (k : ℝ) + α_shift) - 1 / 2)| +
            |∑ k ∈ Finset.Ioc K_lo K,
              ArithmeticFunction.vonMangoldt k *
                (Int.fract ((X : ℝ) / (k : ℝ) + α_shift) - 1 / 2)| :=
            abs_add_le _ _
        _ ≤ (3 + C_band) * (X : ℝ) ^ β := by linarith only [hlo_bd, hband_bd]
        _ ≤ C * (X : ℝ) ^ β := mul_le_mul_of_nonneg_right (le_max_right _ _) hXβ_nn
  · have hX_lt : (X : ℝ) < X₀ := lt_of_not_ge hX_big
    have h1 := abs_sum_vonMangoldt_shifted_Icc_le_three_mul_t180 X K (X : ℝ) α_shift
    have hpow_split : (X : ℝ) ^ θ' = (X : ℝ) ^ (θ' - β) * (X : ℝ) ^ β := by
      rw [← Real.rpow_add hX_pos, sub_add_cancel]
    have hθ_sub_β_nn : 0 ≤ θ' - β := by dsimp [β, η]; linarith only [hθ_lo, hθ_hi]
    have hX_rpow : (X : ℝ) ^ (θ' - β) ≤ X₀ ^ (θ' - β) :=
      Real.rpow_le_rpow hX_pos.le hX_lt.le hθ_sub_β_nn
    have hC_le : 3 * X₀ ^ (θ' - β) ≤ C := le_max_left _ _
    calc |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ) + α_shift) - 1 / 2)|
        ≤ 3 * (K : ℝ) := h1
      _ ≤ 3 * (X : ℝ) ^ θ' := by linarith only [hK_le]
      _ = 3 * ((X : ℝ) ^ (θ' - β) * (X : ℝ) ^ β) := by rw [hpow_split]
      _ = (3 * (X : ℝ) ^ (θ' - β)) * (X : ℝ) ^ β := by ring
      _ ≤ (3 * X₀ ^ (θ' - β)) * (X : ℝ) ^ β := by gcongr
      _ ≤ C * (X : ℝ) ^ β := mul_le_mul_of_nonneg_right hC_le hXβ_nn

/-- **T180.3 (Optimal `1`-Step Weyl `∀ θ < 17 / 30` `χ_{-4}`-Twisted Von Mangoldt Sawtooth Cancellation)**:
For every `θ < 17 / 30`, there exist `0 < β < 1 / 2` and `C > 0` bounding the `χ_{-4}`-twisted shifted
von Mangoldt sawtooth sum up to `K ≤ X ^ θ` by `C * X ^ β` uniformly in `α_shift : ℝ`. -/
theorem exists_abs_sum_chiFour_vonMangoldt_fract_lt_seventeen_thirtieths {θ : ℝ} (hθ : θ < 17 / 30) :
    ∃ β C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < C ∧ ∀ (X K : ℕ) (α_shift : ℝ),
      1 ≤ X → (K : ℝ) ≤ (X : ℝ) ^ θ →
        |∑ k ∈ Finset.Icc 2 K,
          chiFourReal k * ArithmeticFunction.vonMangoldt k *
            (Int.fract (((X : ℝ) / 4) / (k : ℝ) + α_shift) - 1 / 2)| ≤
          C * (X : ℝ) ^ β := by
  set θ' : ℝ := max (64 / 113 : ℝ) ((θ + 17 / 30) / 2)
  have hθ_le : θ ≤ θ' := le_trans (by linarith only [hθ]) (le_max_right _ _)
  have hθ_lo : 64 / 113 ≤ θ' := le_max_left _ _
  have hθ_hi : θ' < 17 / 30 := max_lt (by norm_num) (by linarith only [hθ])
  set η : ℝ := 17 / 30 - θ'
  set j : ℝ := 1 / 15 - (3 / 4) * η
  set ε_div : ℝ := η / 40
  set ε_log : ℝ := η / 120
  set β_band : ℝ := 1 / 2 - η / 10
  set β : ℝ := 1 / 2 - η / 20
  have hη_pos : 0 < η := by dsimp [η]; linarith only [hθ_hi]
  have hη_hi : η ≤ 1 / 3390 := by dsimp [η]; linarith only [hθ_lo]
  have hε_div_pos : 0 < ε_div := by dsimp [ε_div]; linarith only [hη_pos]
  have hε_log_pos : 0 < ε_log := by dsimp [ε_log]; linarith only [hη_pos]
  have hε_log_le1 : ε_log ≤ 1 := by dsimp [ε_log]; linarith only [hη_hi]
  have hβ_pos : 0 < β := by dsimp [β]; linarith only [hη_hi]
  have hβ_lt : β < 1 / 2 := by dsimp [β]; linarith only [hη_pos]
  obtain ⟨C₀, hC₀, hdiv_le⟩ := card_divisors_le_const_mul_rpow_of_pos hε_div_pos
  set X₀ : ℝ := (2 : ℝ) ^ (200000 : ℝ)
  set C_band : ℝ := 4800 + 64000000000 * C₀ * (1 / ε_log) ^ 6
  set C : ℝ := max (3 * X₀ ^ (θ' - β)) (3 + C_band)
  refine ⟨β, C, hβ_pos, hβ_lt, lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun X K α_shift hX1_nat hK_le_θ ↦ ?_⟩
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1_nat
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX1]
  have hK_le : (K : ℝ) ≤ (X : ℝ) ^ θ' :=
    hK_le_θ.trans (Real.rpow_le_rpow_of_exponent_le hX1 hθ_le)
  have hXβ_nn : 0 ≤ (X : ℝ) ^ β := Real.rpow_nonneg hX_pos.le _
  by_cases hX_big : X₀ ≤ (X : ℝ)
  · obtain ⟨_, _, hJ_rpow, _, _, hK_rpow⟩ :=
      rpow_bounds_of_two_pow_200000_t180 hX_big hθ_lo hθ_hi
    set K_lo : ℕ := Nat.floor ((X : ℝ) ^ (2 / 5 : ℝ))
    have hK_lo_bd := floor_bounds_of_ge_t180 (by linarith only [hK_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ))
    have hK_lo_ge2 : 2 ≤ K_lo := by
      have : (2 : ℝ) ≤ (K_lo : ℝ) := by linarith only [hK_lo_bd.1, hK_rpow]
      exact_mod_cast this
    have h25_le_β : (2 / 5 : ℝ) ≤ β := by dsimp [β]; linarith only [hη_hi]
    have h_pre_le : (K_lo : ℝ) ≤ (X : ℝ) ^ β :=
      hK_lo_bd.2.trans (Real.rpow_le_rpow_of_exponent_le hX1 h25_le_β)
    by_cases hK_split : K ≤ K_lo
    · have h1 := abs_sum_chiFourReal_vonMangoldt_shifted_Icc_le_three_mul_t180 X K α_shift
      have hK_le_Klo : (K : ℝ) ≤ (K_lo : ℝ) := by exact_mod_cast hK_split
      have hC_ge : 3 ≤ C := le_trans (by linarith only [show 0 ≤ C_band by positivity]) (le_max_right _ _)
      calc |∑ k ∈ Finset.Icc 2 K,
            chiFourReal k * ArithmeticFunction.vonMangoldt k *
              (Int.fract (((X : ℝ) / 4) / (k : ℝ) + α_shift) - 1 / 2)|
          ≤ 3 * (K : ℝ) := h1
        _ ≤ 3 * (K_lo : ℝ) := by linarith only [hK_le_Klo]
        _ ≤ 3 * (X : ℝ) ^ β := by linarith only [h_pre_le]
        _ ≤ C * (X : ℝ) ^ β := mul_le_mul_of_nonneg_right hC_ge hXβ_nn
    · have hK_lt : K_lo < K := lt_of_not_ge hK_split
      have hsplit_set : Finset.Icc 2 K = Finset.Icc 2 K_lo ∪ Finset.Ioc K_lo K := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        omega
      have hdisj : Disjoint (Finset.Icc 2 K_lo) (Finset.Ioc K_lo K) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2
        omega
      rw [hsplit_set, Finset.sum_union hdisj]
      have hlo_bd : |∑ k ∈ Finset.Icc 2 K_lo,
          chiFourReal k * ArithmeticFunction.vonMangoldt k *
            (Int.fract (((X : ℝ) / 4) / (k : ℝ) + α_shift) - 1 / 2)| ≤
          3 * (X : ℝ) ^ β := by
        have h1 := abs_sum_chiFourReal_vonMangoldt_shifted_Icc_le_three_mul_t180 X K_lo α_shift
        linarith only [h1, h_pre_le]
      set S_band : Finset ℕ := Finset.Ioc K_lo K
      let w₁ : ℕ → ℝ := fun k ↦ if k % 4 = 1 then ArithmeticFunction.vonMangoldt k else 0
      let w₃ : ℕ → ℝ := fun k ↦ if k % 4 = 3 then ArithmeticFunction.vonMangoldt k else 0
      let f : ℕ → ℝ := fun k ↦ ((X : ℝ) / 4) / (k : ℝ) + α_shift
      have hw₁_nn : ∀ k ∈ S_band, 0 ≤ w₁ k := fun k _ ↦ by
        dsimp [w₁]; split_ifs; exact ArithmeticFunction.vonMangoldt_nonneg; exact le_refl 0
      have hw₃_nn : ∀ k ∈ S_band, 0 ≤ w₃ k := fun k _ ↦ by
        dsimp [w₃]; split_ifs; exact ArithmeticFunction.vonMangoldt_nonneg; exact le_refl 0
      have hband_split :
          (∑ k ∈ S_band,
            chiFourReal k * ArithmeticFunction.vonMangoldt k * (Int.fract (f k) - 1 / 2)) =
            (∑ k ∈ S_band, w₁ k * (Int.fract (f k) - 1 / 2)) -
            (∑ k ∈ S_band, w₃ k * (Int.fract (f k) - 1 / 2)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [w₁, w₃, chiFourReal]
        have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hk4 with h | h | h | h
        · have h2 : k % 2 = 0 := by omega
          simp [h, h2]
        · have h2 : k % 2 = 1 := by omega
          simp [h, h2]
        · have h2 : k % 2 = 0 := by omega
          simp [h, h2]
        · have h2 : k % 2 = 1 := by omega
          simp [h, h2]
      set J : ℕ := Nat.floor ((X : ℝ) ^ j)
      have hJ_bd := floor_bounds_of_ge_t180 (by linarith only [hJ_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ j)
      have hJ_ge2 : 2 ≤ J := by
        have h1 : (2 : ℝ) ≤ (J : ℝ) := by dsimp [J]; linarith only [hJ_bd.1, hJ_rpow]
        exact_mod_cast h1
      have hsaw1 := abs_sum_mul_fract_sub_half_le_trig_sum S_band w₁ hw₁_nn f hJ_ge2
      have hsaw3 := abs_sum_mul_fract_sub_half_le_trig_sum S_band w₃ hw₃_nn f hJ_ge2
      have hw_err : ∀ (w : ℕ → ℝ), (∀ k ∈ S_band, w k ≤ ArithmeticFunction.vonMangoldt k) →
          200 * ((∑ k ∈ S_band, w k) / (J : ℝ)) ≤ 2400 * (X : ℝ) ^ β := by
        intro w hw_le
        have hsub : S_band ⊆ Finset.Icc 2 K := by
          intro k hk
          simp only [S_band, Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢
          omega
        have hsumΛ : ∑ k ∈ S_band, w k ≤ 6 * (K : ℝ) := by
          calc ∑ k ∈ S_band, w k
              ≤ ∑ k ∈ S_band, ArithmeticFunction.vonMangoldt k := Finset.sum_le_sum hw_le
            _ ≤ ∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
            _ ≤ 6 * (K : ℝ) := sum_vonMangoldt_Icc_two_le_t180 K
        have hS_6 : ∑ k ∈ S_band, w k ≤ 6 * (X : ℝ) ^ θ' := by
          linarith only [hsumΛ, hK_le]
        have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
        have hdiv : (∑ k ∈ S_band, w k) / (J : ℝ) ≤
            (6 * (X : ℝ) ^ θ') / ((X : ℝ) ^ j / 2) :=
          (div_le_div_of_nonneg_right hS_6 hJ_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hJ_bd.1)
        have hEq : (6 * (X : ℝ) ^ θ') / ((X : ℝ) ^ j / 2) = 12 * (X : ℝ) ^ (θ' - j) := by
          rw [show (6 * (X : ℝ) ^ θ') / ((X : ℝ) ^ j / 2) =
              12 * ((X : ℝ) ^ θ' / (X : ℝ) ^ j) by ring,
            ← Real.rpow_sub hX_pos]
        have hexp_saw : θ' - j ≤ β := by
          dsimp [j, β, η]
          linarith only [hθ_hi]
        have hpow : (X : ℝ) ^ (θ' - j) ≤ (X : ℝ) ^ β :=
          Real.rpow_le_rpow_of_exponent_le hX1 hexp_saw
        linarith only [hdiv, hEq, hpow]
      have herr1 : 200 * ((∑ k ∈ S_band, w₁ k) / (J : ℝ)) ≤ 2400 * (X : ℝ) ^ β :=
        hw_err w₁ (fun k _ ↦ by
          dsimp [w₁]; split_ifs; exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg)
      have herr3 : 200 * ((∑ k ∈ S_band, w₃ k) / (J : ℝ)) ≤ 2400 * (X : ℝ) ^ β :=
        hw_err w₃ (fun k _ ↦ by
          dsimp [w₃]; split_ifs; exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg)
      have hTypeI_chi : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
          24 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
          (∀ b ∈ Finset.Ico D B, 0 ≤ w b) → 0 ≤ w B →
          (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
          ‖∑ b ∈ Finset.Ico D B,
              ((w b * chiFourReal b : ℝ) : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
            200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)) :=
        fun w hD hDB hB2 hy0 hwnn hwB hwmono ↦
          norm_sum_typeI_chiFourReal_weyl_one_sixth_all_pos_le w hD hDB hB2 hy0 hwnn hwB hwmono
      have hband_one := sum_inv_norm_band_exp_le_t180 hθ_lo hθ_hi
        (χ := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ by ring) (fun _ ↦ by norm_num) hTypeI_one_t180
        hC₀ hdiv_le hX_big le_rfl (by linarith only [hX_pos]) hK_lo_bd.1 hK_le hK_lt
      have hband_chi := sum_inv_norm_band_exp_le_t180 hθ_lo hθ_hi
        (χ := chiFourReal) chiFourReal_mul_and_period_four_sum.1 chiFourReal_abs_le_one_t180 hTypeI_chi
        hC₀ hdiv_le hX_big le_rfl (by linarith only [hX_pos]) hK_lo_bd.1 hK_le hK_lt
      set L1 : ℝ := 1 + Real.log (X : ℝ)
      have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
      have hL1_ge1 : 1 ≤ L1 := by dsimp [L1]; linarith
      have hθ_le1 : θ' ≤ 1 := by linarith only [hθ_hi]
      have heven_norm : ∀ h : ℕ,
          ‖∑ k ∈ S_band.filter (fun k ↦ ¬ Odd k),
            (ArithmeticFunction.vonMangoldt k : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ ≤ L1 := by
        intro h
        have htri := norm_sum_le (S_band.filter (fun k ↦ ¬ Odd k))
          (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ)))
        have hsum_le : (∑ k ∈ S_band.filter (fun k ↦ ¬ Odd k),
            ‖(ArithmeticFunction.vonMangoldt k : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖) =
            ∑ k ∈ S_band.filter (fun k ↦ ¬ Odd k), ArithmeticFunction.vonMangoldt k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_mul, Andrica.Vendor.norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hsub : S_band.filter (fun k ↦ ¬ Odd k) ⊆ (Finset.Ioc 0 K).filter (fun k ↦ ¬ Odd k) :=
          Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_left (Nat.zero_le K_lo))
        have hle_0K : (∑ k ∈ S_band.filter (fun k ↦ ¬ Odd k), ArithmeticFunction.vonMangoldt k) ≤
            ∑ k ∈ (Finset.Ioc 0 K).filter (fun k ↦ ¬ Odd k), ArithmeticFunction.vonMangoldt k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 K) Odd
          ArithmeticFunction.vonMangoldt).symm
        have hpsiK : ∑ k ∈ Finset.Ioc 0 K, ArithmeticFunction.vonMangoldt k =
            Chebyshev.psi (K : ℝ) - Chebyshev.psi (0 : ℝ) := by
          rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast, Nat.floor_zero, Finset.Ioc_self,
            Finset.sum_empty, sub_zero]
        have hpsiOddK : ∑ k ∈ (Finset.Ioc 0 K).filter Odd, ArithmeticFunction.vonMangoldt k =
            psiOdd (K : ℝ) - psiOdd (0 : ℝ) := by
          rw [psiOdd, psiOdd, Nat.floor_natCast, Nat.floor_zero, Finset.Ioc_self,
            Finset.filter_empty, Finset.sum_empty, sub_zero]
        have hdiff_eq :
            ∑ k ∈ (Finset.Ioc 0 K).filter (fun k ↦ ¬ Odd k), ArithmeticFunction.vonMangoldt k =
              (Chebyshev.psi (K : ℝ) - Chebyshev.psi (0 : ℝ)) - (psiOdd (K : ℝ) - psiOdd (0 : ℝ)) := by
          linarith only [hpart, hpsiK, hpsiOddK]
        have hK1 : 1 ≤ K := by omega
        have hbd := (psi_sub_psiOdd_bounds (Nat.zero_le K) hK1).2
        rw [Nat.cast_zero] at hbd
        have hK_le_X : (K : ℝ) ≤ (X : ℝ) := hK_le.trans
          ((Real.rpow_le_rpow_of_exponent_le hX1 hθ_le1).trans (by rw [Real.rpow_one]))
        have hlogK_le : Real.log (K : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log (by exact_mod_cast hK1) hK_le_X
        linarith only [htri, hsum_le, hle_0K, hdiff_eq, hbd, hlogK_le]
      have hnorm_w_bound : ∀ (s : ℝ), s = 1 ∨ s = -1 →
          (∀ k, (if (if s = 1 then k % 4 = 1 else k % 4 = 3) then ArithmeticFunction.vonMangoldt k else 0) =
            (1 / 2 : ℝ) * ((ArithmeticFunction.vonMangoldt k -
              (if ¬ Odd k then ArithmeticFunction.vonMangoldt k else 0)) +
              s * (chiFourReal k * ArithmeticFunction.vonMangoldt k))) →
          ∀ (w : ℕ → ℝ),
            (∀ k, w k = if (if s = 1 then k % 4 = 1 else k % 4 = 3)
              then ArithmeticFunction.vonMangoldt k else 0) →
          ∀ h : ℕ,
            ‖∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖ ≤
              (1 / 2 : ℝ) *
                (‖∑ k ∈ S_band, ((1 * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                    Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ +
                  L1 +
                  ‖∑ k ∈ S_band, ((chiFourReal k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                    Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖) := by
        intro s hs hwid w hw h
        have hpull :
            (∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)) =
              Andrica.Vendor.e ((h : ℝ) * α_shift) *
                ∑ k ∈ S_band, (w k : ℂ) *
                  Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have harg : (h : ℝ) * f k = (h : ℝ) * α_shift + ((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ) := by
            dsimp [f]; ring
          rw [harg, Andrica.Vendor.e_add]
          ring
        have hnorm_eq :
            ‖∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖ =
              ‖∑ k ∈ S_band, (w k : ℂ) *
                Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ := by
          rw [hpull, norm_mul, Andrica.Vendor.norm_e, one_mul]
        have hsplit_sum :
            (∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))) =
              ((1 / 2 : ℝ) : ℂ) *
                ((∑ k ∈ S_band, ((1 * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                    Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))) -
                  (∑ k ∈ S_band.filter (fun k ↦ ¬ Odd k),
                    (ArithmeticFunction.vonMangoldt k : ℂ) *
                      Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))) +
                  (s : ℂ) * (∑ k ∈ S_band, ((chiFourReal k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                    Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ)))) := by
          rw [Finset.sum_filter, mul_add, mul_sub, ← mul_assoc ((1 / 2 : ℝ) : ℂ) (s : ℂ),
            Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hw k, hwid k]
          split_ifs
          · push_cast; ring
          · push_cast; ring
        rw [hnorm_eq, hsplit_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hs_norm :
            ‖(s : ℂ) * ∑ k ∈ S_band, ((chiFourReal k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ =
              ‖∑ k ∈ S_band, ((chiFourReal k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          rcases hs with rfl | rfl <;> norm_num
        have hev := heven_norm h
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (norm_add_le
          ((∑ k ∈ S_band, ((1 * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))) -
            (∑ k ∈ S_band.filter (fun k ↦ ¬ Odd k),
              (ArithmeticFunction.vonMangoldt k : ℂ) *
                Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))))
          ((s : ℂ) * ∑ k ∈ S_band, ((chiFourReal k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ)))).trans ?_
        have hsub := norm_sub_le
          (∑ k ∈ S_band, ((1 * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ)))
          (∑ k ∈ S_band.filter (fun k ↦ ¬ Odd k),
            (ArithmeticFunction.vonMangoldt k : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ)))
        linarith only [hsub, hs_norm, hev]
      have hw1_id : ∀ k, (if (if (1 : ℝ) = 1 then k % 4 = 1 else k % 4 = 3)
          then ArithmeticFunction.vonMangoldt k else 0) =
          (1 / 2 : ℝ) * ((ArithmeticFunction.vonMangoldt k -
            (if ¬ Odd k then ArithmeticFunction.vonMangoldt k else 0)) +
            (1 : ℝ) * (chiFourReal k * ArithmeticFunction.vonMangoldt k)) := by
        intro k
        simp only [ite_true, one_mul]
        unfold chiFourReal
        have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hk4 with h | h | h | h
        · have h2 : k % 2 = 0 := by omega
          have hno : ¬ Odd k := by rw [Nat.odd_iff]; omega
          simp [h, h2, hno]
        · have h2 : k % 2 = 1 := by omega
          have ho : Odd k := by rw [Nat.odd_iff]; omega
          simp [h, h2, ho]; ring
        · have h2 : k % 2 = 0 := by omega
          have hno : ¬ Odd k := by rw [Nat.odd_iff]; omega
          simp [h, h2, hno]
        · have h2 : k % 2 = 1 := by omega
          have ho : Odd k := by rw [Nat.odd_iff]; omega
          simp [h, h2, ho]
      have hw3_id : ∀ k, (if (if (-1 : ℝ) = 1 then k % 4 = 1 else k % 4 = 3)
          then ArithmeticFunction.vonMangoldt k else 0) =
          (1 / 2 : ℝ) * ((ArithmeticFunction.vonMangoldt k -
            (if ¬ Odd k then ArithmeticFunction.vonMangoldt k else 0)) +
            (-1 : ℝ) * (chiFourReal k * ArithmeticFunction.vonMangoldt k)) := by
        intro k
        have h1ne : ¬ ((-1 : ℝ) = 1) := by norm_num
        simp only [ite_eq_right h1ne]
        unfold chiFourReal
        have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hk4 with h | h | h | h
        · have h2 : k % 2 = 0 := by omega
          have hno : ¬ Odd k := by rw [Nat.odd_iff]; omega
          simp [h, h2, hno]
        · have h2 : k % 2 = 1 := by omega
          have ho : Odd k := by rw [Nat.odd_iff]; omega
          simp [h, h2, ho]
        · have h2 : k % 2 = 0 := by omega
          have hno : ¬ Odd k := by rw [Nat.odd_iff]; omega
          simp [h, h2, hno]
        · have h2 : k % 2 = 1 := by omega
          have ho : Odd k := by rw [Nat.odd_iff]; omega
          simp [h, h2, ho]; ring
      have hj_le1 : j ≤ 1 := by dsimp [j]; linarith only [hη_pos]
      have hharm : ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) ≤ 4 * L1 := by
        have h1 := sum_inv_Icc_one_le_t180 (by omega : 1 ≤ 2 * J)
        have hJ_le_X : 2 * J ≤ 2 * X := by
          have h1' : (J : ℝ) ≤ (X : ℝ) := hJ_bd.2.trans
            ((Real.rpow_le_rpow_of_exponent_le hX1 hj_le1).trans (by rw [Real.rpow_one]))
          have : J ≤ X := by exact_mod_cast h1'
          omega
        have h2 : Real.log ((2 * J : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * J)) (by exact_mod_cast hJ_le_X)
        have hlog2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
          Real.log_mul (by norm_num) hX_pos.ne'
        have h1' : ∑ h ∈ Finset.Icc 1 (2 * J), (1 : ℝ) / (h : ℝ) ≤ 3 + Real.log ((2 * J : ℕ) : ℝ) := h1
        linarith only [h1', h2, hlog2, Real.log_two_lt_d9, hL1_ge1]
      have htrig_w : ∀ (w : ℕ → ℝ),
          (∀ h : ℕ, ‖∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖ ≤
            (1 / 2 : ℝ) *
              (‖∑ k ∈ S_band, ((1 * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                  Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ +
                L1 +
                ‖∑ k ∈ S_band, ((chiFourReal k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                  Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖)) →
          1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) * ‖∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖ ≤
            (C_band / 2 - 2400) * (X : ℝ) ^ β := by
        intro w hpt_w
        have hsum_le :
            ∑ h ∈ Finset.Icc 1 (2 * J),
              (1 / (h : ℝ)) * ‖∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖ ≤
              (1 / 2 : ℝ) * (26000000 * C₀ * L1 ^ 6 * (X : ℝ) ^ β_band) +
              (1 / 2 : ℝ) * (4 * L1 ^ 2) +
              (1 / 2 : ℝ) * (26000000 * C₀ * L1 ^ 6 * (X : ℝ) ^ β_band) := by
          have h1 :
              ∑ h ∈ Finset.Icc 1 (2 * J),
                (1 / (h : ℝ)) * ‖∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖ ≤
                ∑ h ∈ Finset.Icc 1 (2 * J),
                  ((1 / 2 : ℝ) * ((1 / (h : ℝ)) *
                      ‖∑ k ∈ S_band, ((1 * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                        Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖) +
                   (1 / 2 : ℝ) * (L1 * (1 / (h : ℝ))) +
                   (1 / 2 : ℝ) * ((1 / (h : ℝ)) *
                      ‖∑ k ∈ S_band, ((chiFourReal k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                        Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖)) := by
            refine Finset.sum_le_sum fun h _ ↦ ?_
            have hm := mul_le_mul_of_nonneg_left (hpt_w h) (by positivity : 0 ≤ (1 / (h : ℝ)))
            linarith only [hm]
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
          have hL1_harm : L1 * ∑ h ∈ Finset.Icc 1 (2 * J), 1 / (h : ℝ) ≤ 4 * L1 ^ 2 := by
            have := mul_le_mul_of_nonneg_left hharm (by positivity : 0 ≤ L1)
            linarith only [this]
          exact h1.trans (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hband_one (by norm_num))
            (mul_le_mul_of_nonneg_left hL1_harm (by norm_num)))
            (mul_le_mul_of_nonneg_left hband_chi (by norm_num)))
        have hL2_le_6 : L1 ^ 2 ≤ L1 ^ 6 := pow_le_pow_right₀ hL1_ge1 (by omega)
        have hβband_nn : 0 ≤ β_band := by dsimp [β_band]; linarith only [hη_hi]
        have hX16_ge1 : 1 ≤ (X : ℝ) ^ β_band := Real.one_le_rpow hX1 hβband_nn
        have hL2_bd : (1 / 2 : ℝ) * (4 * L1 ^ 2) ≤
            1000 * C₀ * L1 ^ 6 * (X : ℝ) ^ β_band := by
          have h1 : 2 * L1 ^ 2 ≤ 2 * L1 ^ 6 := by linarith only [hL2_le_6]
          have h2 : 2 * L1 ^ 6 ≤ 2 * C₀ * L1 ^ 6 * (X : ℝ) ^ β_band := by
            have hL6_nn : 0 ≤ L1 ^ 6 := by positivity
            have h1_le : 1 ≤ C₀ * (X : ℝ) ^ β_band := by nlinarith only [hC₀, hX16_ge1]
            calc 2 * L1 ^ 6 = 2 * L1 ^ 6 * 1 := by ring
              _ ≤ 2 * L1 ^ 6 * (C₀ * (X : ℝ) ^ β_band) :=
                  mul_le_mul_of_nonneg_left h1_le (by positivity)
              _ = 2 * C₀ * L1 ^ 6 * (X : ℝ) ^ β_band := by ring
          have hCL6X_nn : 0 ≤ C₀ * L1 ^ 6 * (X : ℝ) ^ β_band := by positivity
          linarith only [h1, h2, hCL6X_nn]
        have hCL6X_nn : 0 ≤ C₀ * L1 ^ 6 * (X : ℝ) ^ β_band := by positivity
        have h1200_le :
            1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
              (1 / (h : ℝ)) * ‖∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖ ≤
              (32000000000 : ℝ) * C₀ * L1 ^ 6 * (X : ℝ) ^ β_band := by
          have hsum_tot :
              ∑ h ∈ Finset.Icc 1 (2 * J),
                (1 / (h : ℝ)) * ‖∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖ ≤
                26001000 * C₀ * L1 ^ 6 * (X : ℝ) ^ β_band := by
            linarith only [hsum_le, hL2_bd]
          linarith only [hsum_tot, hCL6X_nn]
        have hL1_6_le : L1 ^ 6 ≤ (1 / ε_log) ^ 6 * (X : ℝ) ^ (6 * ε_log) := by
          have hlog := one_add_log_le_rpow_of_pos_t180 hε_log_pos hε_log_le1 hX1
          have h6 : L1 ^ 6 ≤ ((1 / ε_log) * (X : ℝ) ^ ε_log) ^ 6 := by
            change (1 + Real.log (X : ℝ)) ^ 6 ≤ _
            gcongr
          have hpow : ((1 / ε_log) * (X : ℝ) ^ ε_log) ^ 6 =
              (1 / ε_log) ^ 6 * (X : ℝ) ^ (6 * ε_log) := by
            rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ ε_log), ← Real.rpow_mul hX_pos.le]
            push_cast
            ring_nf
          linarith only [h6, hpow]
        have hprod_exp : (X : ℝ) ^ (6 * ε_log) * (X : ℝ) ^ β_band = (X : ℝ) ^ β := by
          rw [← Real.rpow_add hX_pos, show 6 * ε_log + β_band = β by dsimp [ε_log, β_band, β]; ring]
        have hC₀_nn : 0 ≤ C₀ := by linarith only [hC₀]
        calc 1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
              (1 / (h : ℝ)) * ‖∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖
            ≤ 32000000000 * C₀ * L1 ^ 6 * (X : ℝ) ^ β_band := h1200_le
          _ ≤ 32000000000 * C₀ * ((1 / ε_log) ^ 6 * (X : ℝ) ^ (6 * ε_log)) * (X : ℝ) ^ β_band := by
              gcongr
          _ = 32000000000 * C₀ * (1 / ε_log) ^ 6 * ((X : ℝ) ^ (6 * ε_log) * (X : ℝ) ^ β_band) := by
              ring
          _ = 32000000000 * C₀ * (1 / ε_log) ^ 6 * (X : ℝ) ^ β := by rw [hprod_exp]
          _ = (C_band / 2 - 2400) * (X : ℝ) ^ β := by dsimp [C_band]; ring
      have htrig1 := htrig_w w₁ (hnorm_w_bound 1 (Or.inl rfl) hw1_id w₁ (fun k ↦ by simp [w₁]))
      have htrig3 := htrig_w w₃ (hnorm_w_bound (-1) (Or.inr rfl) hw3_id w₃
        (fun k ↦ by
          dsimp [w₃]
          have hne : ¬ ((-1 : ℝ) = 1) := by norm_num
          simp only [hne, ite_false]))
      have hband_bd :
          |∑ k ∈ S_band,
            chiFourReal k * ArithmeticFunction.vonMangoldt k * (Int.fract (f k) - 1 / 2)| ≤
            C_band * (X : ℝ) ^ β := by
        rw [hband_split]
        calc |(∑ k ∈ S_band, w₁ k * (Int.fract (f k) - 1 / 2)) -
              (∑ k ∈ S_band, w₃ k * (Int.fract (f k) - 1 / 2))|
            ≤ |∑ k ∈ S_band, w₁ k * (Int.fract (f k) - 1 / 2)| +
              |∑ k ∈ S_band, w₃ k * (Int.fract (f k) - 1 / 2)| :=
              abs_sub _ _
          _ ≤ (2400 * (X : ℝ) ^ β + (C_band / 2 - 2400) * (X : ℝ) ^ β) +
              (2400 * (X : ℝ) ^ β + (C_band / 2 - 2400) * (X : ℝ) ^ β) :=
              add_le_add (hsaw1.trans (add_le_add herr1 htrig1))
                (hsaw3.trans (add_le_add herr3 htrig3))
          _ = C_band * (X : ℝ) ^ β := by ring
      calc |∑ k ∈ Finset.Icc 2 K_lo,
              chiFourReal k * ArithmeticFunction.vonMangoldt k *
                (Int.fract (((X : ℝ) / 4) / (k : ℝ) + α_shift) - 1 / 2) +
            ∑ k ∈ Finset.Ioc K_lo K,
              chiFourReal k * ArithmeticFunction.vonMangoldt k *
                (Int.fract (((X : ℝ) / 4) / (k : ℝ) + α_shift) - 1 / 2)|
          ≤ |∑ k ∈ Finset.Icc 2 K_lo,
              chiFourReal k * ArithmeticFunction.vonMangoldt k *
                (Int.fract (((X : ℝ) / 4) / (k : ℝ) + α_shift) - 1 / 2)| +
            |∑ k ∈ Finset.Ioc K_lo K,
              chiFourReal k * ArithmeticFunction.vonMangoldt k *
                (Int.fract (((X : ℝ) / 4) / (k : ℝ) + α_shift) - 1 / 2)| :=
            abs_add_le _ _
        _ ≤ (3 + C_band) * (X : ℝ) ^ β := by linarith only [hlo_bd, hband_bd]
        _ ≤ C * (X : ℝ) ^ β := mul_le_mul_of_nonneg_right (le_max_right _ _) hXβ_nn
  · have hX_lt : (X : ℝ) < X₀ := lt_of_not_ge hX_big
    have h1 := abs_sum_chiFourReal_vonMangoldt_shifted_Icc_le_three_mul_t180 X K α_shift
    have hpow_split : (X : ℝ) ^ θ' = (X : ℝ) ^ (θ' - β) * (X : ℝ) ^ β := by
      rw [← Real.rpow_add hX_pos, sub_add_cancel]
    have hθ_sub_β_nn : 0 ≤ θ' - β := by dsimp [β, η]; linarith only [hθ_lo, hθ_hi]
    have hX_rpow : (X : ℝ) ^ (θ' - β) ≤ X₀ ^ (θ' - β) :=
      Real.rpow_le_rpow hX_pos.le hX_lt.le hθ_sub_β_nn
    have hC_le : 3 * X₀ ^ (θ' - β) ≤ C := le_max_left _ _
    calc |∑ k ∈ Finset.Icc 2 K,
          chiFourReal k * ArithmeticFunction.vonMangoldt k *
            (Int.fract (((X : ℝ) / 4) / (k : ℝ) + α_shift) - 1 / 2)|
        ≤ 3 * (K : ℝ) := h1
      _ ≤ 3 * (X : ℝ) ^ θ' := by linarith only [hK_le]
      _ = 3 * ((X : ℝ) ^ (θ' - β) * (X : ℝ) ^ β) := by rw [hpow_split]
      _ = (3 * (X : ℝ) ^ (θ' - β)) * (X : ℝ) ^ β := by ring
      _ ≤ (3 * X₀ ^ (θ' - β)) * (X : ℝ) ^ β := by gcongr
      _ ≤ C * (X : ℝ) ^ β := mul_le_mul_of_nonneg_right hC_le hXβ_nn

/-! ### Part 3: Unconditional `∀ θ < 17 / 30` Floor-Free Cofactor Gateway (`T180.4`) -/

private lemma psi_sub_psi_le_three_log_sq_of_not_andricaAt_t180 {n : ℕ} (hnot : ¬ AndricaAt n) :
    Chebyshev.psi (counterexampleUpper n : ℝ) - Chebyshev.psi (nthPrime n : ℝ) ≤
      3 * (Real.log (counterexampleUpper n : ℝ)) ^ 2 := by
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hH_pos : 1 ≤ H := by
    unfold H andricaSpan
    omega
  have hp_le_U1 : p ≤ U - 1 := by omega
  have hU1_le_U : U - 1 ≤ U := Nat.sub_le U 1
  have hU_ge3 : 3 ≤ U := by omega
  have hno_primes_U1 : Chebyshev.theta ((U - 1 : ℕ) : ℝ) = Chebyshev.theta (p : ℝ) := by
    have hnot_lt : ¬ Chebyshev.theta (p : ℝ) <
        Chebyshev.theta ((Real.sqrt (p : ℝ) + 1) ^ 2) :=
      fun hlt ↦ hnot ((andricaAt_iff_theta_lt_sq n).mpr hlt)
    have hfloor : Chebyshev.theta ((Real.sqrt (p : ℝ) + 1) ^ 2) = Chebyshev.theta (U : ℝ) := by
      rw [Chebyshev.theta_eq_theta_coe_floor]
      rfl
    have hle1 : Chebyshev.theta (U : ℝ) ≤ Chebyshev.theta (p : ℝ) := by
      rw [← hfloor]
      exact not_lt.mp hnot_lt
    have hle1' : Chebyshev.theta ((U - 1 : ℕ) : ℝ) ≤ Chebyshev.theta (U : ℝ) :=
      Chebyshev.theta_mono (by exact_mod_cast hU1_le_U)
    have hle2 : Chebyshev.theta (p : ℝ) ≤ Chebyshev.theta ((U - 1 : ℕ) : ℝ) :=
      Chebyshev.theta_mono (by exact_mod_cast hp_le_U1)
    linarith
  have hgap : ((U - 1 : ℕ) : ℝ) - (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
    have hU1_sub : ((U - 1 : ℕ) : ℝ) - (p : ℝ) = (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) := by
      have hnat : U - 1 = p + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := by
        have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
        omega
      have hreal : ((U - 1 : ℕ) : ℝ) = (p : ℝ) + (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast hnat
      linarith
    rw [hU1_sub]
    exact Nat.floor_le (by positivity)
  have hpsi_U1 :
      Chebyshev.psi ((U - 1 : ℕ) : ℝ) - Chebyshev.psi (p : ℝ) ≤
        2 * (Real.log ((U - 1 : ℕ) : ℝ)) ^ 2 :=
    (psi_sub_psi_le_two_log_sq_of_primeFree
      (by exact_mod_cast hp2) (by exact_mod_cast hp_le_U1) hgap hno_primes_U1).2
  have hlog_U1_le : Real.log ((U - 1 : ℕ) : ℝ) ≤ Real.log (U : ℝ) := by
    have hU1_pos : (0 : ℝ) < ((U - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < U - 1)
    exact Real.log_le_log hU1_pos (by exact_mod_cast hU1_le_U)
  have hlog_U1_nn : 0 ≤ Real.log ((U - 1 : ℕ) : ℝ) := by
    have hU1_ge1 : (1 : ℝ) ≤ ((U - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ U - 1)
    exact Real.log_nonneg hU1_ge1
  have hlog_sq_mono : (Real.log ((U - 1 : ℕ) : ℝ)) ^ 2 ≤ (Real.log (U : ℝ)) ^ 2 := by
    gcongr
  have hpsi_step :
      Chebyshev.psi (U : ℝ) - Chebyshev.psi ((U - 1 : ℕ) : ℝ) =
        ArithmeticFunction.vonMangoldt U := by
    rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast, Nat.floor_natCast]
    have hsub : Finset.Ioc 0 (U - 1) ⊆ Finset.Ioc 0 U := Finset.Ioc_subset_Ioc_right hU1_le_U
    have hsdiff : Finset.Ioc 0 U \ Finset.Ioc 0 (U - 1) = {U} := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_singleton]
      omega
    have hsum := Finset.sum_sdiff hsub (f := fun k ↦ ArithmeticFunction.vonMangoldt k)
    rw [hsdiff, Finset.sum_singleton] at hsum
    linarith
  have hΛ_le : ArithmeticFunction.vonMangoldt U ≤ Real.log (U : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  have h1_le_logU : 1 ≤ Real.log (U : ℝ) := by
    have he_le_3 : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have he_le_U : Real.exp 1 ≤ (U : ℝ) := le_trans he_le_3 (by exact_mod_cast hU_ge3)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (U : ℝ) := Real.log_le_log (Real.exp_pos 1) he_le_U
  have hlogU_le_sq : Real.log (U : ℝ) ≤ (Real.log (U : ℝ)) ^ 2 := by nlinarith
  linarith

private lemma exists_asymmetric_centered_cofactor_gateway_of_frac_littleO_eps_t180
    (K : ℕ → ℕ) {δ ε' : ℝ} (hδ : 0 < δ) (hε' : 0 < ε')
    (hK_top : Filter.Tendsto K Filter.atTop Filter.atTop)
    (hD_top : Filter.Tendsto (fun n ↦ counterexampleUpper n / K n) Filter.atTop Filter.atTop)
    (hK_le : ∀ᶠ n in Filter.atTop, K n ≤ nthPrime n)
    (hfrac : ∃ C : ℝ, ∀ n : ℕ,
      |andricaVonMangoldtFracSumUpTo n (K n)| ≤ C * (nthPrime n : ℝ) ^ (1 / 2 - δ : ℝ)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ Finset.Icc 2 (counterexampleUpper n / K n),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi ((max (K n) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) ≤
        (1 - ε') * (andricaSpan n : ℝ) →
      AndricaAt n := by
  set ε₁ : ℝ := min ε' (1 / 2)
  have hε₁_pos : 0 < ε₁ := lt_min hε' (by norm_num)
  have hε₁_le : ε₁ ≤ ε' := min_le_left _ _
  have hmert_tend :=
    Metric.tendsto_atTop.mp tendsto_sum_vonMangoldt_div_sub_log_neg_eulerMascheroni
      (ε₁ / 8 : ℝ) (by positivity)
  obtain ⟨D₁, hD₁⟩ := hmert_tend
  set D₀ : ℕ := max D₁ (Nat.ceil (8 / ε₁) + 1)
  have hMert_asym : ∀ K' D' : ℕ, D₀ ≤ K' → D₀ ≤ D' →
      (∑ k ∈ Finset.Icc 2 K', ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (∑ d ∈ Finset.Icc 2 D', (1 : ℝ) / (d : ℝ)) ≤
        Real.log (K' : ℝ) + Real.log (D' : ℝ) - 1 + ε₁ / 4 := by
    intro K' D' hK' hD'
    have hK'_ge_D1 : D₁ ≤ K' := le_trans (le_max_left _ _) hK'
    have hD'_ge_ceil : Nat.ceil (8 / ε₁) + 1 ≤ D' := le_trans (le_max_right _ _) hD'
    have hD'_ge1 : 1 ≤ D' := by omega
    have h1 := hD₁ K' hK'_ge_D1
    rw [Real.dist_eq] at h1
    have h1' := (abs_lt.mp h1).2
    have h2 := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le hD'_ge1
    have h2' := (abs_le.mp h2).2
    have hD'_pos : (0 : ℝ) < (D' : ℝ) := by exact_mod_cast (by omega : 0 < D')
    have hinv_le : 1 / (D' : ℝ) ≤ ε₁ / 8 := by
      have hceil : 8 / ε₁ ≤ (Nat.ceil (8 / ε₁) : ℝ) := Nat.le_ceil (8 / ε₁)
      have hD'_ge_R : 8 / ε₁ ≤ (D' : ℝ) := by
        have : (Nat.ceil (8 / ε₁) : ℝ) ≤ (D' : ℝ) := by exact_mod_cast (by omega : Nat.ceil (8 / ε₁) ≤ D')
        linarith only [hceil, this]
      have h1 : 1 ≤ (ε₁ / 8) * (D' : ℝ) := by
        have := (div_le_iff₀ hε₁_pos).mp hD'_ge_R
        linarith only [this]
      exact (div_le_iff₀ hD'_pos).mpr h1
    have hIcc_split : Finset.Icc 1 D' = insert 1 (Finset.Icc 2 D') := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 D' := by simp
    have hharm : (∑ d ∈ Finset.Icc 1 D', (1 : ℝ) / (d : ℝ)) =
        1 + ∑ d ∈ Finset.Icc 2 D', (1 : ℝ) / (d : ℝ) := by
      rw [hIcc_split, Finset.sum_insert hnot]
      norm_num
    linarith
  obtain ⟨C, hC⟩ := hfrac
  set C' : ℝ := max 1 C
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have h_rpow_top : Filter.Tendsto (fun n ↦ (nthPrime n : ℝ) ^ δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp hp_atTop
  set P₀ : ℝ := max 100000 (max ((1536 / ε₁) ^ (4 : ℝ)) ((10 / ε₁) ^ (2 : ℝ)))
  have hev : ∀ᶠ n in Filter.atTop,
      D₀ ≤ K n ∧
      D₀ ≤ counterexampleUpper n / K n ∧
      K n ≤ nthPrime n ∧
      P₀ ≤ (nthPrime n : ℝ) ∧
      (2 / ε₁) * C' ≤ (nthPrime n : ℝ) ^ δ :=
    (hK_top.eventually_ge_atTop D₀).and
      ((hD_top.eventually_ge_atTop D₀).and
        (hK_le.and
          ((hp_atTop.eventually_ge_atTop P₀).and
            (h_rpow_top.eventually_ge_atTop ((2 / ε₁) * C')))))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, fun n hn hcentered ↦ ?_⟩
  by_contra hnot
  rcases hN₀ n hn with ⟨hK_ge_D₀, hD_ge_D₀, hK_le_p, hp_ge_P₀, hδ_ge⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set K' := K n
  set D' := U / K'
  have hp_ge_100k : (100000 : ℝ) ≤ (p : ℝ) := (le_max_left _ _).trans hp_ge_P₀
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsqrt_p_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqrt_p_ge316 : 316 ≤ Real.sqrt (p : ℝ) := by
    have : (316 : ℝ) ^ 2 ≤ (p : ℝ) := by linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 316)] using Real.sqrt_le_sqrt this
  have hsqrt_p_ge_eps : 10 / ε₁ ≤ Real.sqrt (p : ℝ) := by
    have h1 : (10 / ε₁) ^ (2 : ℝ) ≤ (p : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hp_ge_P₀
    have h2 : (10 / ε₁) ^ (2 : ℕ) ≤ (p : ℝ) := by simpa using h1
    have := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (by positivity)] at this
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hH_bounds : 2 * Real.sqrt (p : ℝ) < (H : ℝ) ∧ (H : ℝ) ≤ 2 * Real.sqrt (p : ℝ) + 1 := by
    have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
    rw [hH_def]
    push_cast
    exact ⟨by linarith [Nat.lt_floor_add_one (2 * Real.sqrt (p : ℝ))],
      by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * Real.sqrt (p : ℝ))]⟩
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith
  have hcentered' :
      (∑ d ∈ Finset.Icc 2 D',
        ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
            Chebyshev.psi ((max K' (p / d) : ℕ) : ℝ)) -
          (H : ℝ) / (d : ℝ))) ≤
        (1 - ε₁) * (H : ℝ) := by
    have h1 : (1 - ε') * (H : ℝ) ≤ (1 - ε₁) * (H : ℝ) := by
      have : 1 - ε' ≤ 1 - ε₁ := by linarith only [hε₁_le]
      exact mul_le_mul_of_nonneg_right this hH_pos.le
    exact hcentered.trans h1
  have hU_le_sq : (U : ℝ) ≤ (Real.sqrt (p : ℝ) + 1) ^ 2 := by
    have hU_le_nat : U ≤ ⌊(Real.sqrt (p : ℝ) + 1) ^ 2⌋₊ := le_rfl
    exact (Nat.le_floor_iff (by positivity)).mp hU_le_nat
  have hU_le_2p : (U : ℝ) ≤ 2 * (p : ℝ) := by
    have hsq : (Real.sqrt (p : ℝ) + 1) ^ 2 = (p : ℝ) + 2 * Real.sqrt (p : ℝ) + 1 := by
      rw [add_sq, Real.sq_sqrt hp_pos.le]
      ring
    nlinarith
  have hp_le_U : (p : ℝ) ≤ (U : ℝ) := by
    have : p ≤ U := by rw [hU_eq]; omega
    exact_mod_cast this
  have hU_pos : (0 : ℝ) < (U : ℝ) := by linarith
  have hK'_ge_1 : 1 ≤ K' := le_trans (by omega) (le_trans (le_max_right _ _) hK_ge_D₀)
  have hD'_ge_1 : 1 ≤ D' := le_trans (by omega) (le_trans (le_max_right _ _) hD_ge_D₀)
  have hK'_pos : (0 : ℝ) < (K' : ℝ) := by exact_mod_cast hK'_ge_1
  have hD'_pos : (0 : ℝ) < (D' : ℝ) := by exact_mod_cast hD'_ge_1
  have hlogK_add_logD_le : Real.log (K' : ℝ) + Real.log (D' : ℝ) ≤ Real.log (U : ℝ) := by
    have hmul_le : (K' : ℝ) * (D' : ℝ) ≤ (U : ℝ) := by
      exact_mod_cast Nat.mul_div_le U K'
    rw [← Real.log_mul hK'_pos.ne' hD'_pos.ne']
    exact Real.log_le_log (mul_pos hK'_pos hD'_pos) hmul_le
  have hlogU_le : Real.log (U : ℝ) ≤ Real.log (p : ℝ) + 2 / Real.sqrt (p : ℝ) := by
    have h1 : Real.log (U : ℝ) ≤ Real.log ((Real.sqrt (p : ℝ) + 1) ^ 2) :=
      Real.log_le_log hU_pos hU_le_sq
    have h2 : Real.log ((Real.sqrt (p : ℝ) + 1) ^ 2) = 2 * Real.log (Real.sqrt (p : ℝ) + 1) := by
      rw [Real.log_pow]; norm_num
    have h3 : Real.sqrt (p : ℝ) + 1 = Real.sqrt (p : ℝ) * (1 + 1 / Real.sqrt (p : ℝ)) := by
      field_simp [hsqrt_p_pos.ne']
    have h4 : Real.log (Real.sqrt (p : ℝ) + 1) =
        Real.log (Real.sqrt (p : ℝ)) + Real.log (1 + 1 / Real.sqrt (p : ℝ)) := by
      rw [h3, Real.log_mul hsqrt_p_pos.ne' (by positivity)]
    have h5 : Real.log (1 + 1 / Real.sqrt (p : ℝ)) ≤ 1 / Real.sqrt (p : ℝ) := by
      have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / Real.sqrt (p : ℝ))
      linarith
    have h6 : 2 * Real.log (Real.sqrt (p : ℝ)) = Real.log (p : ℝ) := by
      rw [Real.log_sqrt hp_pos.le]; ring
    have h2div : 2 * (1 / Real.sqrt (p : ℝ)) = 2 / Real.sqrt (p : ℝ) := by ring
    linarith only [h1, h2, h4, h5, h6, h2div]
  have hH_log_diff : (H : ℝ) * (Real.log (U : ℝ) - Real.log (p : ℝ)) ≤ 5 := by
    have hdiff : Real.log (U : ℝ) - Real.log (p : ℝ) ≤ 2 / Real.sqrt (p : ℝ) := by linarith
    calc (H : ℝ) * (Real.log (U : ℝ) - Real.log (p : ℝ))
        ≤ (H : ℝ) * (2 / Real.sqrt (p : ℝ)) := mul_le_mul_of_nonneg_left hdiff hH_pos.le
      _ ≤ (2 * Real.sqrt (p : ℝ) + 1) * (2 / Real.sqrt (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hH_bounds.2 (by positivity)
      _ = 4 + 2 / Real.sqrt (p : ℝ) := by field_simp [hsqrt_p_pos.ne']; ring
      _ ≤ 5 := by
          have : 2 / Real.sqrt (p : ℝ) ≤ 1 := by
            rw [div_le_one hsqrt_p_pos]; linarith
          linarith
  have hlog_sq_le_64_rpow : ∀ y : ℝ, 1 ≤ y → (Real.log y) ^ 2 ≤ 64 * y ^ (1 / 4 : ℝ) := by
    intro y hy1
    have hy_pos : 0 < y := by linarith
    have hy8_pos : 0 < y ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hy_pos _
    have h1 : Real.log y = 8 * Real.log (y ^ (1 / 8 : ℝ)) := by
      rw [Real.log_rpow hy_pos]; ring
    have h2 : Real.log (y ^ (1 / 8 : ℝ)) ≤ y ^ (1 / 8 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hy8_pos
    have h3 : Real.log y ≤ 8 * y ^ (1 / 8 : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
    calc (Real.log y) ^ 2 ≤ (8 * y ^ (1 / 8 : ℝ)) ^ 2 := by gcongr
      _ = 64 * (y ^ (1 / 8 : ℝ)) ^ 2 := by ring
      _ = 64 * y ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]
          norm_num
  have hp14_ge : 1536 / ε₁ ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (1536 / ε₁) ^ (4 : ℝ) ≤ (p : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hp_ge_P₀
    have h2 : ((1536 / ε₁) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : ((1536 / ε₁) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = 1536 / ε₁ := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hp14_pos : 0 < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
  have hpiece1 : 3 * (Real.log (U : ℝ)) ^ 2 ≤ (ε₁ / 4) * (H : ℝ) := by
    have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      have hpow : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ 2 ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 4 ≠ 0)).mp hpow
    have hU_14 : (U : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 4 : ℝ) := by
      calc (U : ℝ) ^ (1 / 4 : ℝ) ≤ (2 * (p : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hU_pos.le hU_le_2p (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hp_pos.le
        _ ≤ 2 * (p : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h2_14 hp14_pos.le
    have hlogU_sq := hlog_sq_le_64_rpow (U : ℝ) (by linarith)
    have hp12_eq : (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (p : ℝ) := by
      rw [← Real.rpow_add hp_pos, show (1 / 4 : ℝ) + (1 / 4 : ℝ) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
    calc 3 * (Real.log (U : ℝ)) ^ 2 ≤ 3 * (64 * (U : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
      _ ≤ 3 * (64 * (2 * (p : ℝ) ^ (1 / 4 : ℝ))) := by gcongr
      _ = 384 * (p : ℝ) ^ (1 / 4 : ℝ) := by ring
      _ ≤ (ε₁ / 4) * (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := by
          have : 384 ≤ (ε₁ / 4) * (p : ℝ) ^ (1 / 4 : ℝ) := by
            have h := mul_le_mul_of_nonneg_left hp14_ge (by positivity : 0 ≤ ε₁ / 4)
            have heq : (ε₁ / 4) * (1536 / ε₁) = 384 := by field_simp [hε₁_pos.ne']; norm_num
            linarith only [h, heq]
          calc 384 * (p : ℝ) ^ (1 / 4 : ℝ) ≤ ((ε₁ / 4) * (p : ℝ) ^ (1 / 4 : ℝ)) * (p : ℝ) ^ (1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_right this hp14_pos.le
            _ = _ := by ring
      _ = (ε₁ / 4) * Real.sqrt (p : ℝ) := by rw [mul_assoc, hp12_eq]
      _ ≤ (ε₁ / 4) * (H : ℝ) := by
          exact mul_le_mul_of_nonneg_left (by linarith [hH_bounds.1]) (by positivity)
  have hpiece4 : (5 : ℝ) ≤ (ε₁ / 4) * (H : ℝ) := by
    have h1 : 5 ≤ (ε₁ / 2) * Real.sqrt (p : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hsqrt_p_ge_eps (by positivity : 0 ≤ ε₁ / 2)
      have heq : (ε₁ / 2) * (10 / ε₁) = 5 := by field_simp [hε₁_pos.ne']; norm_num
      linarith only [h, heq]
    have h2 : (ε₁ / 2) * Real.sqrt (p : ℝ) ≤ (ε₁ / 4) * (H : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity : 0 ≤ ε₁ / 4)
      linarith only [h]
    linarith only [h1, h2]
  have hfrac_bound : -(ε₁ / 4) * (H : ℝ) ≤ andricaVonMangoldtFracSumUpTo n K' := by
    have hC_le : C ≤ C' := le_max_right _ _
    have hp_rpow_nn : 0 ≤ (p : ℝ) ^ (1 / 2 - δ : ℝ) := Real.rpow_nonneg hp_pos.le _
    have h1 : |andricaVonMangoldtFracSumUpTo n K'| ≤ C' * (p : ℝ) ^ (1 / 2 - δ : ℝ) :=
      (hC n).trans (mul_le_mul_of_nonneg_right hC_le hp_rpow_nn)
    have hC'_le : C' ≤ (ε₁ / 2) * (p : ℝ) ^ δ := by
      have h := mul_le_mul_of_nonneg_left hδ_ge (by positivity : 0 ≤ ε₁ / 2)
      have heq : (ε₁ / 2) * ((2 / ε₁) * C') = C' := by field_simp [hε₁_pos.ne']
      linarith only [h, heq]
    have h2 : C' * (p : ℝ) ^ (1 / 2 - δ : ℝ) ≤
        ((ε₁ / 2) * (p : ℝ) ^ δ) * (p : ℝ) ^ (1 / 2 - δ : ℝ) :=
      mul_le_mul_of_nonneg_right hC'_le hp_rpow_nn
    have h3 : ((ε₁ / 2) * (p : ℝ) ^ δ) * (p : ℝ) ^ (1 / 2 - δ : ℝ) =
        (ε₁ / 2) * Real.sqrt (p : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hp_pos,
        show δ + (1 / 2 - δ : ℝ) = (1 / 2 : ℝ) by ring, ← Real.sqrt_eq_rpow]
    have h4 : (ε₁ / 2) * Real.sqrt (p : ℝ) ≤ (ε₁ / 4) * (H : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity : 0 ≤ ε₁ / 4)
      linarith only [h]
    have h_abs : |andricaVonMangoldtFracSumUpTo n K'| ≤ (ε₁ / 4) * (H : ℝ) :=
      h1.trans (h2.trans (h3 ▸ h4))
    linarith [(abs_le.mp h_abs).1]
  have hMert_upper := hMert_asym K' D' hK_ge_D₀ hD_ge_D₀
  have hcof_split :
      (∑ d ∈ Finset.Icc 2 D',
          (Chebyshev.psi ((U / d : ℕ) : ℝ) -
            Chebyshev.psi ((max K' (p / d) : ℕ) : ℝ))) =
        (∑ d ∈ Finset.Icc 2 D',
          ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
              Chebyshev.psi ((max K' (p / d) : ℕ) : ℝ)) -
            (H : ℝ) / (d : ℝ))) +
          (H : ℝ) * (∑ d ∈ Finset.Icc 2 D', (1 : ℝ) / (d : ℝ)) := by
    have hid :
        ∑ d ∈ Finset.Icc 2 D',
            ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
                Chebyshev.psi ((max K' (p / d) : ℕ) : ℝ)) -
              (H : ℝ) / (d : ℝ)) =
          (∑ d ∈ Finset.Icc 2 D',
              (Chebyshev.psi ((U / d : ℕ) : ℝ) -
                Chebyshev.psi ((max K' (p / d) : ℕ) : ℝ))) -
            (H : ℝ) * (∑ d ∈ Finset.Icc 2 D', (1 : ℝ) / (d : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    linarith
  have hcard : (counterexampleInterval n).card = H := by
    rw [card_counterexampleInterval]
    unfold H andricaSpan
    omega
  have hH_nat_pos : 0 < H := by
    unfold H andricaSpan
    omega
  have hne : (counterexampleInterval n).Nonempty := Finset.card_pos.mp (hcard ▸ hH_nat_pos)
  have hsum_gt : (H : ℝ) * Real.log (p : ℝ) <
      ∑ m ∈ counterexampleInterval n, Real.log (m : ℝ) := by
    have hconst : (H : ℝ) * Real.log (p : ℝ) =
        ∑ _m ∈ counterexampleInterval n, Real.log (p : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hconst]
    refine Finset.sum_lt_sum_of_nonempty hne fun m hm ↦ ?_
    rw [counterexampleInterval, Finset.mem_Ioc] at hm
    exact Real.log_lt_log hp_pos (by exact_mod_cast hm.1)
  have hpsi_jump : Chebyshev.psi (U : ℝ) - Chebyshev.psi (p : ℝ) ≤ 3 * (Real.log (U : ℝ)) ^ 2 :=
    psi_sub_psi_le_three_log_sq_of_not_andricaAt_t180 hnot
  have hid := counterexample_asymmetric_hyperbola_exact_frac_psi n K' hK'_ge_1 hK_le_p
  dsimp only at hid
  have hcomb_mert :
      (H : ℝ) * (∑ k ∈ Finset.Icc 2 K', ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (H : ℝ) * (∑ d ∈ Finset.Icc 2 D', (1 : ℝ) / (d : ℝ)) ≤
        (H : ℝ) * Real.log (U : ℝ) - (H : ℝ) + (ε₁ / 4) * (H : ℝ) := by
    have h1 : (∑ k ∈ Finset.Icc 2 K', ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (∑ d ∈ Finset.Icc 2 D', (1 : ℝ) / (d : ℝ)) ≤
        Real.log (U : ℝ) - 1 + ε₁ / 4 := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 hH_pos.le
    linarith
  have hcomb_log : (H : ℝ) * Real.log (U : ℝ) ≤ (H : ℝ) * Real.log (p : ℝ) + 5 := by
    linarith [hH_log_diff]
  linarith [hsum_gt, hid, hpsi_jump, hcof_split, hcentered', hcomb_mert, hcomb_log,
    hfrac_bound, hpiece1, hpiece4]

private lemma psi_Ioc_sub_t180 {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt k) =
      Chebyshev.psi (b : ℝ) - Chebyshev.psi (a : ℝ) := by
  have hsub : Finset.Ioc 0 a ⊆ Finset.Ioc 0 b := Finset.Ioc_subset_Ioc_right hab
  have hsdiff : Finset.Ioc 0 b \ Finset.Ioc 0 a = Finset.Ioc a b := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_Ioc]
    omega
  have h := Finset.sum_sdiff hsub (f := fun k ↦ ArithmeticFunction.vonMangoldt k)
  rw [hsdiff] at h
  rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast, Nat.floor_natCast]
  linarith

private lemma abs_cofactor_sum_sub_chebyshevPsiRemainder_le_t180
    {θ : ℝ} (hθ_lo : 1 / 2 < θ) (hθ_hi : θ < 17 / 30) {n : ℕ}
    (hp_256 : (256 : ℝ) ≤ (nthPrime n : ℝ))
    (hp_lo : (16 : ℝ) ≤ (nthPrime n : ℝ) ^ (θ - 1 / 2 : ℝ))
    (hp_hi : (16 : ℝ) ≤ (nthPrime n : ℝ) ^ (1 - θ : ℝ)) :
    |(∑ d ∈ Finset.Icc 2
          (counterexampleUpper n / Nat.floor ((nthPrime n : ℝ) ^ θ)),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi
              ((max (Nat.floor ((nthPrime n : ℝ) ^ θ)) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) -
      (∑ d ∈ Finset.Icc 2
          (nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ θ)),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ))))| ≤
      1000 * (nthPrime n : ℝ) ^ (23 / 300 : ℝ) := by
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set K := Nat.floor ((p : ℝ) ^ θ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by positivity) hp_256
  have hp1_le : (1 : ℝ) ≤ (p : ℝ) := by linarith only [hp_256]
  have hp_sqrt_ge16 : (16 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    have : (16 : ℝ) ^ 2 ≤ (p : ℝ) := by linarith only [hp_256]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)] using Real.sqrt_le_sqrt this
  have hp_θ_eq : (p : ℝ) ^ θ = (p : ℝ) ^ (θ - 1 / 2 : ℝ) * Real.sqrt (p : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
    congr 1; ring
  have hp_θ_ge : 16 * Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ θ := by
    rw [hp_θ_eq]
    exact mul_le_mul_of_nonneg_right hp_lo (Real.sqrt_nonneg _)
  have hH_le_R : (H : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by
    have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) :=
      Nat.floor_le (by positivity)
    have hH_def : (H : ℝ) = 1 + (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) := by
      unfold H andricaSpan
      push_cast
      rfl
    linarith
  have hH_lt_K : H < K := by
    have hlt_fl : (p : ℝ) ^ θ - 1 < (K : ℝ) := by
      have := Nat.lt_floor_add_one ((p : ℝ) ^ θ)
      linarith
    have hR : (H : ℝ) < (K : ℝ) := by linarith
    exact Nat.cast_lt.mp hR
  have hH_pos : 1 ≤ H := by
    unfold H andricaSpan
    omega
  have hK_pos : 0 < K := by omega
  have hK_pos_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK_le_rpow : (K : ℝ) ≤ (p : ℝ) ^ θ :=
    Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
  have hU_eq : U = p + H := by
    change counterexampleUpper n = nthPrime n + andricaSpan n
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hp_le_U : p ≤ U := by omega
  have hp_div_le_U_div : p / K ≤ U / K := Nat.div_le_div_right hp_le_U
  have hU_div_le : U / K ≤ p / K + 1 := by
    have hp_lt : p < K * (p / K + 1) := Nat.lt_mul_div_succ p hK_pos
    have hU_lt : U < (p / K + 2) * K := by
      have : U < p + K := by omega
      nlinarith
    have hdiv_lt : U / K < p / K + 2 := (Nat.div_lt_iff_lt_mul hK_pos).mpr hU_lt
    omega
  have hp_div_ge_rpow : (p : ℝ) ^ (1 - θ : ℝ) ≤ (p : ℝ) / (K : ℝ) := by
    have h1 : (p : ℝ) / (p : ℝ) ^ θ ≤ (p : ℝ) / (K : ℝ) :=
      div_le_div_of_nonneg_left hp_pos.le hK_pos_R hK_le_rpow
    have h2 : (p : ℝ) / (p : ℝ) ^ θ = (p : ℝ) ^ (1 - θ : ℝ) := by
      rw [show (p : ℝ) / (p : ℝ) ^ θ = (p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ θ by rw [Real.rpow_one],
        ← Real.rpow_sub hp_pos]
    linarith
  have hp_div_K_ge2 : 2 ≤ p / K := by
    have h3K_le_p_R : (3 : ℝ) * (K : ℝ) ≤ (p : ℝ) := by
      have : (3 : ℝ) ≤ (p : ℝ) / (K : ℝ) := by linarith
      exact (le_div_iff₀ hK_pos_R).mp this
    have h3K_le_p : 3 * K ≤ p := by exact_mod_cast h3K_le_p_R
    have h3_le : 3 ≤ p / K := (Nat.le_div_iff_mul_le hK_pos).mpr (by linarith)
    omega
  have hcongr :
      (∑ d ∈ Finset.Icc 2 (p / K),
        ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
            Chebyshev.psi ((max K (p / d) : ℕ) : ℝ)) -
          (H : ℝ) / (d : ℝ))) =
      (∑ d ∈ Finset.Icc 2 (p / K),
        (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((p : ℝ) / (d : ℝ)))) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    have hd_pos : 0 < d := by omega
    have hK_le_pd : K ≤ p / d := by
      have hdK : d * K ≤ p := (Nat.le_div_iff_mul_le hK_pos).mp hd.2
      exact (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
    rw [max_eq_right hK_le_pd]
    have hdiff := psi_div_natCast_sub_eq_chebyshevPsiRemainder_diff (by omega : 1 ≤ d) hp_le_U
    rw [show U - p = H from by omega] at hdiff
    exact hdiff
  have hsplit : U / K = p / K ∨ U / K = p / K + 1 := by omega
  rcases hsplit with heq | hsucc
  · rw [heq, hcongr, sub_self, abs_zero]
    positivity
  · set dstar := p / K + 1
    have hIcc_eq : Finset.Icc 2 (U / K) = insert dstar (Finset.Icc 2 (p / K)) := by
      rw [hsucc]
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hdstar_not_mem : dstar ∉ Finset.Icc 2 (p / K) := by
      simp only [Finset.mem_Icc, dstar]
      omega
    rw [hIcc_eq, Finset.sum_insert hdstar_not_mem, hcongr, add_sub_cancel_right]
    set M := max K (p / dstar)
    have hdstar_pos : 0 < dstar := by omega
    have hK_le_Ud : K ≤ U / dstar := by
      have h1 : dstar * K ≤ U := by
        rw [← hsucc]
        exact Nat.div_mul_le_self U K
      exact (Nat.le_div_iff_mul_le hdstar_pos).mpr (by linarith)
    have hp_le_Ud : p / dstar ≤ U / dstar := Nat.div_le_div_right hp_le_U
    have hM_le_Ud : M ≤ U / dstar := max_le hK_le_Ud hp_le_Ud
    have hK_le_M : K ≤ M := le_max_left K (p / dstar)
    have hpsi_eq : Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) =
        ∑ k ∈ Finset.Ioc M (U / dstar), ArithmeticFunction.vonMangoldt k :=
      (psi_Ioc_sub_t180 hM_le_Ud).symm
    have hpsi_nonneg : 0 ≤ Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) := by
      rw [hpsi_eq]
      exact Finset.sum_nonneg fun k _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    have hU_le_2p : U ≤ 2 * p := by
      have hH_le_p : H ≤ p := by
        have hp_le_K : (K : ℝ) ≤ (p : ℝ) := by
          have : (p : ℝ) ^ θ ≤ (p : ℝ) := by
            simpa using Real.rpow_le_rpow_of_exponent_le hp1_le (by linarith only [hθ_hi] : θ ≤ 1)
          linarith
        have hK_le_p : K ≤ p := by exact_mod_cast hp_le_K
        omega
      omega
    have hlog_U : Real.log (U : ℝ) ≤ 200 * (p : ℝ) ^ (1 / 100 : ℝ) := by
      have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
      have hU_le_R : (U : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hU_le_2p
      have h1 : Real.log (U : ℝ) ≤ Real.log (2 * (p : ℝ)) := Real.log_le_log hU_pos hU_le_R
      have h2 : Real.log (2 * (p : ℝ)) = 100 * Real.log ((2 * (p : ℝ)) ^ (1 / 100 : ℝ)) := by
        rw [Real.log_rpow (by positivity)]
        ring
      have h3 : Real.log ((2 * (p : ℝ)) ^ (1 / 100 : ℝ)) ≤ (2 * (p : ℝ)) ^ (1 / 100 : ℝ) :=
        Real.log_le_self (by positivity)
      have h4 : (2 * (p : ℝ)) ^ (1 / 100 : ℝ) =
          (2 : ℝ) ^ (1 / 100 : ℝ) * (p : ℝ) ^ (1 / 100 : ℝ) :=
        Real.mul_rpow (by norm_num) hp_pos.le
      have h5 : (2 : ℝ) ^ (1 / 100 : ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 100 : ℝ) ≤ 1)
      nlinarith [Real.rpow_nonneg hp_pos.le (1 / 100 : ℝ)]
    have hdstar_ge : (p : ℝ) ^ (1 - θ : ℝ) ≤ (dstar : ℝ) := by
      have hp_lt_Kd : p < K * dstar := Nat.lt_mul_div_succ p hK_pos
      have hp_lt_Kd_R : (p : ℝ) < (K : ℝ) * (dstar : ℝ) := by exact_mod_cast hp_lt_Kd
      have h1 : (p : ℝ) / (K : ℝ) < (dstar : ℝ) := (div_lt_iff₀ hK_pos_R).mpr (by linarith)
      linarith
    have hH_div_dstar : (H : ℝ) / (dstar : ℝ) ≤ 3 * (p : ℝ) ^ (1 / 15 : ℝ) := by
      have hdstar_pos_R : (0 : ℝ) < (dstar : ℝ) := by exact_mod_cast hdstar_pos
      have hp_div_pos : (0 : ℝ) < (p : ℝ) ^ (1 - θ : ℝ) := Real.rpow_pos_of_pos hp_pos _
      have h1 : (H : ℝ) / (dstar : ℝ) ≤ (3 * Real.sqrt (p : ℝ)) / (p : ℝ) ^ (1 - θ : ℝ) :=
        div_le_div₀ (by positivity) hH_le_R hp_div_pos hdstar_ge
      have h2 : (3 * Real.sqrt (p : ℝ)) / (p : ℝ) ^ (1 - θ : ℝ) = 3 * (p : ℝ) ^ (θ - 1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hp_pos]
        congr 2; ring
      have h3 : (p : ℝ) ^ (θ - 1 / 2 : ℝ) ≤ (p : ℝ) ^ (1 / 15 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp1_le (by linarith only [hθ_hi])
      linarith
    have hcount_le : ((U / dstar - M : ℕ) : ℝ) ≤ (H : ℝ) / (dstar : ℝ) := by
      have hp_lt_Kd : p < K * dstar := Nat.lt_mul_div_succ p hK_pos
      have hmul_le : (U / dstar - K) * dstar ≤ H := by
        have h1 : (U / dstar - K) * dstar = (U / dstar) * dstar - K * dstar :=
          Nat.sub_mul (U / dstar) K dstar
        have h2 : (U / dstar) * dstar ≤ U := Nat.div_mul_le_self U dstar
        omega
      have hsub_le : U / dstar - M ≤ U / dstar - K := Nat.sub_le_sub_left hK_le_M _
      have hmul_le_R : ((U / dstar - M : ℕ) : ℝ) * (dstar : ℝ) ≤ (H : ℝ) := by
        have h_nat : (U / dstar - M) * dstar ≤ H :=
          le_trans (Nat.mul_le_mul_right dstar hsub_le) hmul_le
        exact_mod_cast h_nat
      have hdstar_pos_R : (0 : ℝ) < (dstar : ℝ) := by exact_mod_cast hdstar_pos
      exact (le_div_iff₀ hdstar_pos_R).mpr hmul_le_R
    have hpsi_le : Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) ≤
        600 * (p : ℝ) ^ (23 / 300 : ℝ) := by
      rw [hpsi_eq]
      have hsum_le :
          (∑ k ∈ Finset.Ioc M (U / dstar), ArithmeticFunction.vonMangoldt k) ≤
            ∑ _k ∈ Finset.Ioc M (U / dstar), Real.log (U : ℝ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Ioc] at hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk_le_U : (k : ℝ) ≤ (U : ℝ) := by
          have : k ≤ U := le_trans hk.2 (Nat.div_le_self U dstar)
          exact_mod_cast this
        exact le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log hk_pos hk_le_U)
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hsum_le
      have h1 : ((U / dstar - M : ℕ) : ℝ) * Real.log (U : ℝ) ≤
          (3 * (p : ℝ) ^ (1 / 15 : ℝ)) * (200 * (p : ℝ) ^ (1 / 100 : ℝ)) := by
        refine mul_le_mul (le_trans hcount_le hH_div_dstar) hlog_U ?_ (by positivity)
        exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U))
      have h2 : (3 * (p : ℝ) ^ (1 / 15 : ℝ)) * (200 * (p : ℝ) ^ (1 / 100 : ℝ)) =
          600 * (p : ℝ) ^ (23 / 300 : ℝ) := by
        rw [show (3 * (p : ℝ) ^ (1 / 15 : ℝ)) * (200 * (p : ℝ) ^ (1 / 100 : ℝ)) =
            600 * ((p : ℝ) ^ (1 / 15 : ℝ) * (p : ℝ) ^ (1 / 100 : ℝ)) by ring,
          ← Real.rpow_add hp_pos]
        norm_num
      linarith
    have hp_1_15_le : (p : ℝ) ^ (1 / 15 : ℝ) ≤ (p : ℝ) ^ (23 / 300 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num)
    have hH_div_nonneg : 0 ≤ (H : ℝ) / (dstar : ℝ) := by positivity
    rw [abs_le]
    constructor <;> linarith

/-- **T180.4 (Unconditional `∀ θ < 17 / 30` Floor-Free Cofactor Chebyshev Remainder Gateway)**:
Upgrades `T162.4` (`64 / 113`) to the full `1`-step Weyl range `1 / 2 < θ < 17 / 30`: bounding the floor-free
Chebyshev remainder sum up to `d ≤ p_n / ⌊p_n^θ⌋` (`≍ p_n^{13/30 + ε}`) by `(1 - ε) * H` forces `AndricaAt n`. -/
theorem exists_unconditional_floorFree_cofactor_gateway_lt_seventeen_thirtieths
    {θ ε : ℝ} (hθ_lo : 1 / 2 < θ) (hθ_hi : θ < 17 / 30) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ Finset.Icc 2 (nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ θ)),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (1 - ε) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  obtain ⟨β, C₀, hβ_pos, hβ_lt, _hC₀_pos, hC₀⟩ :=
    exists_abs_sum_vonMangoldt_fract_lt_seventeen_thirtieths hθ_hi
  set δ : ℝ := 1 / 2 - β
  have hδ : 0 < δ := by dsimp [δ]; linarith only [hβ_lt]
  let K : ℕ → ℕ := fun n ↦ Nat.floor ((nthPrime n : ℝ) ^ θ)
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hθ_pos : 0 < θ := by linarith only [hθ_lo]
  have hθ_sub_pos : 0 < θ - 1 / 2 := by linarith only [hθ_lo]
  have h1_sub_θ_pos : 0 < 1 - θ := by linarith only [hθ_hi]
  have hK_top : Filter.Tendsto K Filter.atTop Filter.atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hθ_pos).comp hp_atTop)
  have hK_le : ∀ᶠ n in Filter.atTop, K n ≤ nthPrime n := by
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hp1 : (1 : ℝ) ≤ (nthPrime n : ℝ) := by
      exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) (two_le_nthPrime n))
    have hpow : (nthPrime n : ℝ) ^ θ ≤ (nthPrime n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp1 (by linarith only [hθ_hi] : θ ≤ 1)
    exact Nat.floor_le_of_le hpow
  have hD_top : Filter.Tendsto (fun n ↦ counterexampleUpper n / K n) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    have h_rpow_sub : Filter.Tendsto (fun n ↦ (nthPrime n : ℝ) ^ (1 - θ : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop h1_sub_θ_pos).comp hp_atTop
    have hev : ∀ᶠ n in Filter.atTop,
        (16 : ℝ) ≤ (nthPrime n : ℝ) ∧
          max 1 ((B : ℝ) + 1) ≤ (nthPrime n : ℝ) ^ (1 - θ : ℝ) ∧
          (2 : ℝ) ≤ (nthPrime n : ℝ) ^ θ :=
      (hp_atTop.eventually_ge_atTop 16).and
        ((h_rpow_sub.eventually_ge_atTop (max 1 ((B : ℝ) + 1))).and
          (((tendsto_rpow_atTop hθ_pos).comp hp_atTop).eventually_ge_atTop 2))
    refine hev.mono fun n hn ↦ ?_
    rcases hn with ⟨hp16, hp_sub, hp_θ2⟩
    have hp_pos : (0 : ℝ) < (nthPrime n : ℝ) := by linarith
    have hK_pos : 0 < K n := Nat.floor_pos.mpr (by linarith)
    have hK_pos_R : (0 : ℝ) < (K n : ℝ) := by exact_mod_cast hK_pos
    have hK_le_rpow : (K n : ℝ) ≤ (nthPrime n : ℝ) ^ θ :=
      Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
    have hp_le_U : nthPrime n ≤ counterexampleUpper n := by
      have hU := counterexampleUpper_eq n
      omega
    have hlt_mul : counterexampleUpper n < K n * (counterexampleUpper n / K n + 1) :=
      Nat.lt_mul_div_succ (counterexampleUpper n) hK_pos
    have hlt_R : (nthPrime n : ℝ) < (K n : ℝ) * ((counterexampleUpper n / K n : ℕ) : ℝ) + (K n : ℝ) := by
      have h1 : (nthPrime n : ℝ) ≤ (counterexampleUpper n : ℝ) := by exact_mod_cast hp_le_U
      have h2 : (counterexampleUpper n : ℝ) < (K n : ℝ) * (((counterexampleUpper n / K n + 1 : ℕ) : ℝ)) := by
        exact_mod_cast hlt_mul
      push_cast at h2
      linarith only [h1, h2]
    have hdiv_lt : (nthPrime n : ℝ) / (K n : ℝ) < ((counterexampleUpper n / K n : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hK_pos_R]
      linarith only [hlt_R]
    have hp_sub_le_div : (nthPrime n : ℝ) ^ (1 - θ : ℝ) ≤ (nthPrime n : ℝ) / (K n : ℝ) := by
      have h1 : (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ θ ≤ (nthPrime n : ℝ) / (K n : ℝ) :=
        div_le_div_of_nonneg_left hp_pos.le hK_pos_R hK_le_rpow
      have h2 : (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ θ = (nthPrime n : ℝ) ^ (1 - θ : ℝ) := by
        rw [show (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ θ =
            (nthPrime n : ℝ) ^ (1 : ℝ) / (nthPrime n : ℝ) ^ θ by rw [Real.rpow_one],
          ← Real.rpow_sub hp_pos]
      linarith only [h1, h2]
    have hB_lt : (B : ℝ) < ((counterexampleUpper n / K n : ℕ) : ℝ) + 1 := by
      have hB1 : (B : ℝ) + 1 ≤ max 1 ((B : ℝ) + 1) := le_max_right _ _
      linarith only [hp_sub, hB1, hp_sub_le_div, hdiv_lt]
    have hB_lt_nat : B < counterexampleUpper n / K n + 1 := by exact_mod_cast hB_lt
    omega
  have hfrac' : ∃ C : ℝ, ∀ n : ℕ,
      |andricaVonMangoldtFracSumUpTo n (K n)| ≤ C * (nthPrime n : ℝ) ^ (1 / 2 - δ : ℝ) := by
    refine ⟨max (3 * C₀) 42, fun n ↦ ?_⟩
    have hexp : (1 / 2 - δ : ℝ) = β := by dsimp [δ]; ring
    rw [hexp]
    set p := nthPrime n
    set U := counterexampleUpper n
    have hp2 : 2 ≤ p := two_le_nthPrime n
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    have hpβ_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ β := Real.one_le_rpow hp1 hβ_pos.le
    by_cases hp7 : 7 ≤ p
    · have hp_le_U : p ≤ U := by
        have hU := counterexampleUpper_eq n
        omega
      have hU_le_2p : U ≤ 2 * p := by
        have hU_eq : U = p + 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := counterexampleUpper_eq n
        have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := Nat.floor_le (by positivity)
        have hsqrt_le : 2 * Real.sqrt (p : ℝ) + 1 ≤ (p : ℝ) := by
          have hp7R : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
          have hsq : (2 * Real.sqrt (p : ℝ)) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hp_pos.le]
            nlinarith only [hp7R]
          nlinarith only [hsq, Real.sqrt_nonneg (p : ℝ), hp7R]
        have hU_R : (U : ℝ) = (p : ℝ) + 1 + (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) := by exact_mod_cast hU_eq
        have hU_2p_R : (U : ℝ) ≤ 2 * (p : ℝ) := by linarith only [hU_R, hfl, hsqrt_le]
        exact_mod_cast hU_2p_R
      have hK_le_p : (K n : ℝ) ≤ (p : ℝ) ^ θ :=
        Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
      have hK_le_U : (K n : ℝ) ≤ (U : ℝ) ^ θ :=
        hK_le_p.trans (Real.rpow_le_rpow hp_pos.le (by exact_mod_cast hp_le_U) hθ_pos.le)
      have heq :
          andricaVonMangoldtFracSumUpTo n (K n) =
            (∑ k ∈ Finset.Icc 2 (K n),
              ArithmeticFunction.vonMangoldt k * (Int.fract ((U : ℝ) / (k : ℝ) + 0) - 1 / 2)) -
            (∑ k ∈ Finset.Icc 2 (K n),
              ArithmeticFunction.vonMangoldt k * (Int.fract ((p : ℝ) / (k : ℝ) + 0) - 1 / 2)) := by
        unfold andricaVonMangoldtFracSumUpTo
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [add_zero, add_zero, Int.fract_div_natCast_eq_div_natCast_mod,
          Int.fract_div_natCast_eq_div_natCast_mod]
        ring
      have hbd_U := hC₀ U (K n) 0 (by omega) hK_le_U
      have hbd_p := hC₀ p (K n) 0 (by omega) hK_le_p
      have hU_rpow : (U : ℝ) ^ β ≤ 2 * (p : ℝ) ^ β := by
        calc (U : ℝ) ^ β ≤ (2 * (p : ℝ)) ^ β :=
              Real.rpow_le_rpow (by positivity) (by exact_mod_cast hU_le_2p) hβ_pos.le
          _ = (2 : ℝ) ^ β * (p : ℝ) ^ β := Real.mul_rpow (by norm_num) hp_pos.le
          _ ≤ 2 * (p : ℝ) ^ β := by
              have h2_le : (2 : ℝ) ^ β ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hβ_lt])
              rw [Real.rpow_one] at h2_le
              exact mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hp_pos.le _)
      have hbd : |andricaVonMangoldtFracSumUpTo n (K n)| ≤ (3 * C₀) * (p : ℝ) ^ β := by
        rw [heq]
        calc |(∑ k ∈ Finset.Icc 2 (K n),
                ArithmeticFunction.vonMangoldt k * (Int.fract ((U : ℝ) / (k : ℝ) + 0) - 1 / 2)) -
              (∑ k ∈ Finset.Icc 2 (K n),
                ArithmeticFunction.vonMangoldt k * (Int.fract ((p : ℝ) / (k : ℝ) + 0) - 1 / 2))|
            ≤ |∑ k ∈ Finset.Icc 2 (K n),
                ArithmeticFunction.vonMangoldt k * (Int.fract ((U : ℝ) / (k : ℝ) + 0) - 1 / 2)| +
              |∑ k ∈ Finset.Icc 2 (K n),
                ArithmeticFunction.vonMangoldt k * (Int.fract ((p : ℝ) / (k : ℝ) + 0) - 1 / 2)| :=
              abs_sub _ _
          _ ≤ C₀ * (U : ℝ) ^ β + C₀ * (p : ℝ) ^ β := add_le_add hbd_U hbd_p
          _ ≤ C₀ * (2 * (p : ℝ) ^ β) + C₀ * (p : ℝ) ^ β := by gcongr
          _ = (3 * C₀) * (p : ℝ) ^ β := by ring
      have hmax : 3 * C₀ ≤ max (3 * C₀) 42 := le_max_left _ _
      exact hbd.trans (mul_le_mul_of_nonneg_right hmax (by positivity))
    · have hK_lt7 : K n ≤ 7 := by
        have h1 : (K n : ℝ) ≤ (p : ℝ) ^ θ := Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
        have h2 : (p : ℝ) ^ θ ≤ (p : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hp1 (by linarith only [hθ_hi] : θ ≤ 1)
        have hK_le_p : K n ≤ p := by exact_mod_cast (h1.trans h2)
        omega
      have h1 : |andricaVonMangoldtFracSumUpTo n (K n)| ≤ ∑ k ∈ Finset.Icc 2 (K n), ArithmeticFunction.vonMangoldt k := by
        unfold andricaVonMangoldtFracSumUpTo
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hUm : ((U % k : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast Nat.mod_lt U (by omega : 0 < k)
        have hpm : ((p % k : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast Nat.mod_lt p (by omega : 0 < k)
        have hdiv_le : |(((U % k : ℕ) : ℝ) - ((p % k : ℕ) : ℝ)) / (k : ℝ)| ≤ 1 := by
          rw [abs_div, abs_of_pos hk_pos, div_le_one hk_pos]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg hdiv_le
      have h2 := sum_vonMangoldt_Icc_two_le_t180 (K n)
      have h3 : (K n : ℝ) ≤ 7 := by exact_mod_cast hK_lt7
      have h4 : (42 : ℝ) ≤ max (3 * C₀) 42 := le_max_right _ _
      calc |andricaVonMangoldtFracSumUpTo n (K n)|
          ≤ 6 * (K n : ℝ) := h1.trans h2
        _ ≤ 42 := by linarith only [h3]
        _ ≤ 42 * (p : ℝ) ^ β := le_mul_of_one_le_right (by norm_num) hpβ_ge1
        _ ≤ max (3 * C₀) 42 * (p : ℝ) ^ β := mul_le_mul_of_nonneg_right h4 (by positivity)
  obtain ⟨N₁, hN₁⟩ :=
    exists_asymmetric_centered_cofactor_gateway_of_frac_littleO_eps_t180
      K hδ (by positivity : 0 < ε / 2) hK_top hD_top hK_le hfrac'
  have hrpow_lo : Filter.Tendsto (fun n ↦ (nthPrime n : ℝ) ^ (θ - 1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ_sub_pos).comp hp_atTop
  have hrpow_hi : Filter.Tendsto (fun n ↦ (nthPrime n : ℝ) ^ (1 - θ : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop h1_sub_θ_pos).comp hp_atTop
  have hrpow_diff : Filter.Tendsto (fun n ↦ (nthPrime n : ℝ) ^ (127 / 300 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 127 / 300)).comp hp_atTop
  have hev2 : ∀ᶠ n in Filter.atTop,
      (256 : ℝ) ≤ (nthPrime n : ℝ) ∧
        (16 : ℝ) ≤ (nthPrime n : ℝ) ^ (θ - 1 / 2 : ℝ) ∧
        (16 : ℝ) ≤ (nthPrime n : ℝ) ^ (1 - θ : ℝ) ∧
        (1000 / ε : ℝ) ≤ (nthPrime n : ℝ) ^ (127 / 300 : ℝ) :=
    (hp_atTop.eventually_ge_atTop 256).and
      ((hrpow_lo.eventually_ge_atTop 16).and
        ((hrpow_hi.eventually_ge_atTop 16).and
          (hrpow_diff.eventually_ge_atTop (1000 / ε))))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev2
  refine ⟨max N₁ N₂, fun n hn hrem ↦ ?_⟩
  rcases hN₂ n (le_trans (le_max_right N₁ N₂) hn) with ⟨hp256, hp_lo, hp_hi, hp127⟩
  have hp_pos : (0 : ℝ) < (nthPrime n : ℝ) := lt_of_lt_of_le (by positivity) hp256
  have hH_gt : 2 * Real.sqrt (nthPrime n : ℝ) < (andricaSpan n : ℝ) := by
    have h1 : 2 * Real.sqrt (nthPrime n : ℝ) < (⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : (andricaSpan n : ℝ) = (⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ : ℝ) + 1 := by
      unfold andricaSpan
      push_cast
      ring
    linarith
  have h1000_le : 1000 * (nthPrime n : ℝ) ^ (23 / 300 : ℝ) ≤ (ε / 2) * (andricaSpan n : ℝ) := by
    have h1 : 1000 ≤ ε * (nthPrime n : ℝ) ^ (127 / 300 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hp127 hε.le
      have heq : ε * (1000 / ε) = 1000 := by field_simp [hε.ne']
      linarith only [h, heq]
    have h_mul : 1000 * (nthPrime n : ℝ) ^ (23 / 300 : ℝ) ≤
        (ε * (nthPrime n : ℝ) ^ (127 / 300 : ℝ)) * (nthPrime n : ℝ) ^ (23 / 300 : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp_pos.le _)
    have h_exp : (nthPrime n : ℝ) ^ (127 / 300 : ℝ) * (nthPrime n : ℝ) ^ (23 / 300 : ℝ) =
        Real.sqrt (nthPrime n : ℝ) := by
      rw [← Real.rpow_add hp_pos, Real.sqrt_eq_rpow]
      norm_num
    have h2 : 1000 * (nthPrime n : ℝ) ^ (23 / 300 : ℝ) ≤ ε * Real.sqrt (nthPrime n : ℝ) := by
      calc 1000 * (nthPrime n : ℝ) ^ (23 / 300 : ℝ)
          ≤ (ε * (nthPrime n : ℝ) ^ (127 / 300 : ℝ)) * (nthPrime n : ℝ) ^ (23 / 300 : ℝ) := h_mul
        _ = ε * ((nthPrime n : ℝ) ^ (127 / 300 : ℝ) * (nthPrime n : ℝ) ^ (23 / 300 : ℝ)) := by ring
        _ = ε * Real.sqrt (nthPrime n : ℝ) := by rw [h_exp]
    have h3 : ε * Real.sqrt (nthPrime n : ℝ) ≤ (ε / 2) * (andricaSpan n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hH_gt.le (by positivity : 0 ≤ ε / 2)
      linarith only [h]
    linarith only [h2, h3]
  have habs := abs_cofactor_sum_sub_chebyshevPsiRemainder_le_t180 hθ_lo hθ_hi hp256 hp_lo hp_hi
  have hsub_le :
      (∑ d ∈ Finset.Icc 2
          (counterexampleUpper n / Nat.floor ((nthPrime n : ℝ) ^ θ)),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi
              ((max (Nat.floor ((nthPrime n : ℝ) ^ θ)) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) ≤
        (1 - ε / 2) * (andricaSpan n : ℝ) := by
    have hle := (abs_le.mp habs).2
    linarith
  exact hN₁ n (le_trans (le_max_left N₁ N₂) hn) hsub_le

end Andrica
