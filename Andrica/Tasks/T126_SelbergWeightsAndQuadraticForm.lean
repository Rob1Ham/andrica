import Andrica.Vendor.SumMuSqPhi
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Task `T126` — Explicit Elementary Selberg `Λ²` Weights, `|λ_d| ≤ 1` & Exact `1 / J(R) ≤ 1 / log R` Quadratic Form

Isolated Neon proof task (`Andrica/Tasks/T126_SelbergWeightsAndQuadraticForm.lean`).
Read `Andrica/Vendor/SumMuSqPhi.lean` (`lines 1–125` and `250–318`: `log_le_sum_coprime`) and
`research/mathlib_kb/04_discovered_patterns.md` first!

Verified with **`0` violations** across all exact `Fraction` assertions in `research/scratch/wave28_gate0_t126_t129.py`:
Constructs classical Selberg `Λ²` sieve weights purely on `Finset.Icc 1 R` (`zero Mathlib.NumberTheory.SelbergSieve`
boilerplate) and proves all four fundamental Selberg identities:
1. `selbergSumJ_ge_one_and_log_le`: `1 ≤ selbergSumJ R` and `Real.log (R : ℝ) ≤ selbergSumJ R` (`for 1 ≤ R`).
2. `selbergWeight_one_support_and_sifted`: `selbergWeight R 1 = 1`, `selbergWeight R d = 0` for `R < d`, and
   `(∑ d ∈ m.divisors, selbergWeight R d) ^ 2 = 1` whenever `1 ≤ m` has no prime factor `≤ R`.
3. `abs_selbergWeight_le_one`: `|selbergWeight R d| ≤ 1` for all `1 ≤ R` and all `d : ℕ`.
4. `sum_selbergWeight_div_lcm_eq_and_le_inv_log`:
   `∑_{a₁, a₂ ∈ Icc 1 R} selbergWeight R a₁ * selbergWeight R a₂ / lcm(a₁, a₂) = 1 / selbergSumJ R ≤ 1 / Real.log R` (`for 2 ≤ R`).

Complete Proof Guide:
1. **`selbergSumJ_ge_one_and_log_le` (~20 lines)**:
   - Every term `1 / (Nat.totient r : ℝ)` on `S_R := (Finset.Icc 1 R).filter Squarefree` is `≥ 0`, and `1 ∈ S_R` (`1 ≤ R ∧ Squarefree 1`, `Nat.totient 1 = 1`), so `1 ≤ selbergSumJ R` via `Finset.single_le_sum`!
   - `Real.log (R : ℝ) ≤ selbergSumJ R`: directly apply `Andrica.Vendor.Prelim.log_le_sum_coprime (q := 1) (by omega) (R := (R : ℝ)) (by positivity)` (exactly as in `Andrica/BrunTitchmarsh.lean` lines `137–144`)!

2. **`selbergWeight_one_support_and_sifted` (~30 lines)**:
   - At `d = 1`: `1 ∈ (Finset.Icc 1 R).filter Squarefree`, `μ 1 = 1`, `R / 1 = R`, `1 * m = m`, so numerator is `selbergSumJ R`, ratio `= 1` (`div_self` using `0 < selbergSumJ R` from `1 ≤ selbergSumJ R`)!
   - Support: if `R < d`, `d ∉ (Finset.Icc 1 R).filter Squarefree`, so `if_neg` gives `0`.
   - Sifted `m`: if `1 ≤ m` and `∀ p, p.Prime → p ≤ R → ¬ p ∣ m`, rewrite `m.divisors = insert 1 (m.divisors.erase 1)`:
     for every `d ∈ m.divisors.erase 1`, `d ∣ m` and `2 ≤ d` (`since d ≠ 0` and `d ≠ 1`); let `p := d.minFac` (`Nat.minFac_prime (by omega)`). Then `p ∣ d`, so `p ∣ m` and `p ≤ d` (`Nat.minFac_le (by omega)`). If `d ≤ R`, `p ≤ R`, contradicting `¬ p ∣ m`; hence `R < d`, so `selbergWeight R d = 0`! Thus `∑ d ∈ m.divisors, selbergWeight R d = selbergWeight R 1 + 0 = 1`, squared `= 1`!

3. **`abs_selbergWeight_le_one` (~65 lines)**:
   - If `d ∉ (Finset.Icc 1 R).filter Squarefree`, `|0| = 0 ≤ 1`.
   - Now assume `1 ≤ d ≤ R` and `Squarefree d`. Since `|(ArithmeticFunction.moebius d : ℝ)| ≤ 1` (`ArithmeticFunction.abs_moebius_le_one`) and `0 < selbergSumJ R`, it suffices to prove:
     `(d : ℝ) * (∑ m ∈ (Finset.Icc 1 (R / d)).filter (fun m ↦ Squarefree (d * m)), 1 / (Nat.totient (d * m) : ℝ)) ≤ selbergSumJ R`.
   - Note `Squarefree (d * m) ↔ Nat.Coprime d m ∧ Squarefree d ∧ Squarefree m` (`Nat.squarefree_mul_iff`!), so for every `m` in that filter, `Nat.Coprime d m` and `Squarefree m`, hence `Nat.totient (d * m) = Nat.totient d * Nat.totient m` (`Nat.totient_mul`), pulling `1 / (Nat.totient d : ℝ)` out:
     LHS `= ((d : ℝ) / (Nat.totient d : ℝ)) * ∑ m ∈ M_d, 1 / (Nat.totient m : ℝ)` where `M_d := (Finset.Icc 1 (R / d)).filter (fun m ↦ Squarefree m ∧ Nat.Coprime d m)`.
   - Prove helper `div_totient_eq_sum_divisors_inv_totient {d : ℕ} (hd : Squarefree d) : (d : ℝ) / (Nat.totient d : ℝ) = ∑ g ∈ d.divisors, 1 / (Nat.totient g : ℝ)` by `induction d using Nat.recOnPosPrimePosCoprime`:
     * `zero`: `absurd hd not_squarefree_zero`
     * `one`: `simp`
     * `prime_pow p n hp hn`: `Squarefree (p ^ n)` forces `n = 1` (`as in SumMuSqPhi.lean lines 38–44`!), `p.divisors = {1, p}` (`hp.divisors`), `Nat.totient p = p - 1` (`Nat.totient_prime hp`), `field_simp; ring`!
     * `coprime a b _ _ hab iha ihb`: `Squarefree.of_mul_left`, `Squarefree.of_mul_right`, `hab.divisors_mul` (`or Nat.divisors_mul` + `Finset.sum_product` + `Nat.totient_mul (hab.Coprime_divisors ...)`!).
   - Multiply the two sums (`Finset.sum_mul_sum`): `∑ x ∈ d.divisors ×ˢ M_d, 1 / (Nat.totient (x.1 * x.2) : ℝ)` (`since x.1 ∣ d` and `Nat.Coprime d x.2` imply `Nat.Coprime x.1 x.2` via `Nat.Coprime.coprime_dvd_left`!).
   - Map `f (x : ℕ × ℕ) := x.1 * x.2` into `S_R = (Finset.Icc 1 R).filter Squarefree`:
     * Image in `S_R`: `1 ≤ x.1 * x.2`, `x.1 * x.2 ≤ d * (R / d) ≤ R` (`Nat.mul_div_le`), and `Squarefree (x.1 * x.2)` (`Nat.squarefree_mul_iff.mpr ⟨hcop, hd.squarefree_of_dvd hx1, hx2_sqf⟩`)!
     * **Injective on `d.divisors ×ˢ M_d`**: if `g₁ * m₁ = g₂ * m₂` with `gᵢ ∣ d` (`write d = gᵢ * kᵢ`) and `Nat.Coprime d mᵢ`:
       observe `Nat.gcd (gᵢ * mᵢ) d = Nat.gcd (gᵢ * mᵢ) (gᵢ * kᵢ) = gᵢ * Nat.gcd mᵢ kᵢ = gᵢ * 1 = gᵢ` (`Nat.gcd_mul_left` + `(Nat.Coprime.coprime_dvd_left ⟨gᵢ, mul_comm gᵢ kᵢ⟩ hcop_d_mi).symm`)!
       Hence `g₁ = g₂`, and since `0 < g₁`, `m₁ = m₂` (`Nat.eq_of_mul_eq_mul_left`)!
     * Conclude by `Finset.sum_le_sum_of_ne_zero` / `Finset.sum_image` + `Finset.sum_le_sum_of_subset_of_nonneg`!

4. **`sum_selbergWeight_div_lcm_eq_and_le_inv_log` (~85 lines)**:
   - First prove the 30-line Möbius inversion helper for `r ∈ S_R = (Finset.Icc 1 R).filter Squarefree`:
     `∑ a ∈ S_R, (if r ∣ a then selbergWeight R a / (a : ℝ) else 0) = (ArithmeticFunction.moebius r : ℝ) / (selbergSumJ R * (Nat.totient r : ℝ))`:
     * Any `a ∈ S_R` with `r ∣ a` bijects with `k := a / r ∈ (Finset.Icc 1 (R / r)).filter (fun k ↦ Squarefree (r * k))` (`since a = r * k ≤ R ↔ k ≤ R / r`!).
     * Substitute `selbergWeight R (r * k) / (r * k : ℝ) = ((ArithmeticFunction.moebius (r * k) : ℝ) / selbergSumJ R) * ∑ m ∈ (Finset.Icc 1 (R / (r * k))).filter (fun m ↦ Squarefree (r * k * m)), 1 / (Nat.totient (r * k * m) : ℝ)` (`note R / (r * k) = (R / r) / k` via `Nat.div_div_eq_div_mul`!).
     * Since `Squarefree (r * k)` implies `Nat.Coprime r k`, `μ(r * k) = μ(r) * μ(k)` (`ArithmeticFunction.IsMultiplicative.map_mul_of_coprime ArithmeticFunction.isMultiplicative_moebius` or prove on squarefree coprime!).
     * Group `(k, m)` by `n := k * m ∈ (Finset.Icc 1 (R / r)).filter (fun n ↦ Squarefree (r * n))`: for each such `n`, `k` ranges over `n.divisors`, and `∑ k ∈ n.divisors, (ArithmeticFunction.moebius k : ℝ) = if n = 1 then 1 else 0` (`ArithmeticFunction.sum_moebius_mul_zeta_eq` or `Nat.sum_divisors_moebius` — check exact name via `kb_search.py "moebius.*divisors"`!)!
     * Only `n = 1` survives, giving `(μ r : ℝ) / (selbergSumJ R * (Nat.totient r : ℝ))`!
   - Now rewrite `selbergWeight R a₁ * selbergWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ)`:
     * Restrict `a₁, a₂` from `Finset.Icc 1 R` to `S_R` (`outside S_R, selbergWeight = 0`).
     * For `a₁, a₂ ∈ S_R` (`0 < a₁, a₂`), `(a₁ : ℝ) * a₂ = (Nat.gcd a₁ a₂ : ℝ) * (Nat.lcm a₁ a₂ : ℝ)` (`exact_mod_cast (Nat.gcd_mul_lcm a₁ a₂).symm`), so `1 / (Nat.lcm a₁ a₂ : ℝ) = (Nat.gcd a₁ a₂ : ℝ) / ((a₁ : ℝ) * a₂)`.
     * Rewrite `(Nat.gcd a₁ a₂ : ℝ) = ∑ r ∈ (Nat.gcd a₁ a₂).divisors, (Nat.totient r : ℝ)` (`exact_mod_cast (Nat.sum_totient (Nat.gcd a₁ a₂)).symm`).
     * Notice `r ∈ (Nat.gcd a₁ a₂).divisors ↔ r ∈ S_R ∧ r ∣ a₁ ∧ r ∣ a₂` (`since r ∣ a₁ ∈ S_R` implies `1 ≤ r ≤ a₁ ≤ R` and `a₁.squarefree_of_dvd`!).
     * Swap sums to `∑ r ∈ S_R, (Nat.totient r : ℝ) * (∑ a ∈ S_R, if r ∣ a then selbergWeight R a / a else 0) ^ 2`, plug in the Möbius helper (`(μ r : ℝ) ^ 2 = 1` for `Squarefree r`!), simplify to `(1 / selbergSumJ R ^ 2) * selbergSumJ R = 1 / selbergSumJ R`, and bound `≤ 1 / Real.log R` via Step 1 (`0 < Real.log R` for `2 ≤ R`)!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- Squarefree reciprocal-totient sum `J(R) = ∑_{1 ≤ r ≤ R, Squarefree r} 1 / φ(r)`. -/
noncomputable def selbergSumJ (R : ℕ) : ℝ :=
  ∑ r ∈ (Finset.Icc 1 R).filter Squarefree, 1 / (Nat.totient r : ℝ)

/-- Classical Selberg `Λ²` sieve weight `λ_d` supported on squarefree `1 ≤ d ≤ R`. -/
noncomputable def selbergWeight (R d : ℕ) : ℝ :=
  if d ∈ (Finset.Icc 1 R).filter Squarefree then
    ((d : ℝ) * (ArithmeticFunction.moebius d : ℝ) / selbergSumJ R) *
      ∑ m ∈ (Finset.Icc 1 (R / d)).filter (fun m ↦ Squarefree (d * m)),
        1 / (Nat.totient (d * m) : ℝ)
  else 0

/-- **T126.1 (Positivity & Logarithmic Lower Bound on `selbergSumJ`)**:
For all `1 ≤ R`, `1 ≤ selbergSumJ R` and `Real.log (R : ℝ) ≤ selbergSumJ R`. -/
theorem selbergSumJ_ge_one_and_log_le {R : ℕ} (hR : 1 ≤ R) :
    1 ≤ selbergSumJ R ∧ Real.log (R : ℝ) ≤ selbergSumJ R := by
  have h1_mem : 1 ∈ (Finset.Icc 1 R).filter Squarefree :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, squarefree_one⟩
  have hge1 : 1 ≤ selbergSumJ R := by
    have hle := Finset.single_le_sum
      (f := fun r ↦ 1 / (Nat.totient r : ℝ)) (fun _ _ ↦ by positivity) h1_mem
    simp only [Nat.totient_one, Nat.cast_one, div_one] at hle
    exact hle
  have hlog : Real.log (R : ℝ) ≤ selbergSumJ R := by
    have h := Andrica.Vendor.Prelim.log_le_sum_coprime (q := 1) (by omega) (R := (R : ℝ))
      (by positivity)
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul, Nat.floor_natCast] at h
    refine h.trans (le_of_eq (Finset.sum_congr ?_ fun _ _ ↦ rfl))
    ext r
    simp
  exact ⟨hge1, hlog⟩

/-- **T126.2 (Normalization, Support & Sifted Evaluation of `selbergWeight`)**:
For all `1 ≤ R`, `selbergWeight R 1 = 1`, `selbergWeight R d = 0` for `R < d`, and
`(∑ d ∈ m.divisors, selbergWeight R d) ^ 2 = 1` whenever `1 ≤ m` has no prime factor `≤ R`. -/
theorem selbergWeight_one_support_and_sifted {R : ℕ} (hR : 1 ≤ R) :
    selbergWeight R 1 = 1 ∧
      (∀ d : ℕ, R < d → selbergWeight R d = 0) ∧
      (∀ m : ℕ, 1 ≤ m → (∀ p : ℕ, p.Prime → p ≤ R → ¬ p ∣ m) →
        (∑ d ∈ m.divisors, selbergWeight R d) ^ 2 = 1) := by
  have hJ_pos : 0 < selbergSumJ R := by linarith [(selbergSumJ_ge_one_and_log_le hR).1]
  have hone : selbergWeight R 1 = 1 := by
    have h1_mem : 1 ∈ (Finset.Icc 1 R).filter Squarefree :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, squarefree_one⟩
    rw [selbergWeight, ite_eq_left h1_mem]
    simp only [Nat.cast_one, ArithmeticFunction.moebius_apply_one, Int.cast_one, mul_one,
      Nat.div_one, one_mul]
    change (1 / selbergSumJ R) * selbergSumJ R = 1
    exact one_div_mul_cancel hJ_pos.ne'
  have hsupp : ∀ d : ℕ, R < d → selbergWeight R d = 0 := by
    intro d hd
    have hnot : d ∉ (Finset.Icc 1 R).filter Squarefree := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [selbergWeight, ite_eq_right hnot]
  refine ⟨hone, hsupp, ?_⟩
  intro m hm hsifted
  have h1_mem : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hsum : ∑ d ∈ m.divisors, selbergWeight R d = selbergWeight R 1 := by
    refine Finset.sum_eq_single_of_mem 1 h1_mem fun d hd hd1 ↦ ?_
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hd2 : 2 ≤ d := by omega
    by_cases hdR : d ≤ R
    · exfalso
      exact hsifted d.minFac (Nat.minFac_prime (by omega))
        ((Nat.minFac_le hd_pos).trans hdR) ((Nat.minFac_dvd d).trans hd_dvd)
    · exact hsupp d (by omega)
  rw [hsum, hone, one_pow]

private lemma div_totient_eq_sum_divisors_inv_totient {d : ℕ} (hd : Squarefree d) :
    (d : ℝ) / (Nat.totient d : ℝ) = ∑ g ∈ d.divisors, 1 / (Nat.totient g : ℝ) := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    have hn1 : n = 1 := by
      by_contra h
      have : p * p ∣ p ^ n := by
        rw [← pow_two]
        exact pow_dvd_pow p (by omega)
      exact hp.not_isUnit (hd p this)
    subst hn1
    rw [pow_one, hp.divisors, Finset.sum_pair hp.ne_one.symm, Nat.totient_one,
      Nat.totient_prime hp]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      linarith
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    rw [hcast]
    field_simp
    ring
  | zero => exact absurd hd not_squarefree_zero
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    have ha_sq := Squarefree.of_mul_left hd
    have hb_sq := Squarefree.of_mul_right hd
    rw [Nat.totient_mul hab, Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm,
      iha ha_sq, ihb hb_sq, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ ?_
    · intro p hp
      have hp_mem := Finset.mem_product.mp hp
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul
        (Nat.dvd_of_mem_divisors hp_mem.1) (Nat.dvd_of_mem_divisors hp_mem.2),
        (Nat.mul_pos (by omega) (by omega)).ne'⟩
    · intro p₁ hp₁ p₂ hp₂ hmul
      exact hab.mul_injOn_divisors hp₁ hp₂ hmul
    · intro g hg
      obtain ⟨g₁, g₂, hg₁, hg₂, rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hg)
      exact ⟨(g₁, g₂), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hg₁, (by omega)⟩, Nat.mem_divisors.mpr ⟨hg₂, (by omega)⟩⟩, rfl⟩
    · intro p hp
      have hp_mem := Finset.mem_product.mp hp
      have hcop : Nat.Coprime p.1 p.2 :=
        (hab.coprime_dvd_left (Nat.dvd_of_mem_divisors hp_mem.1)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hp_mem.2)
      rw [Nat.totient_mul hcop, Nat.cast_mul]
      ring

/-- **T126.3 (Uniform Pointwise Bound `|λ_d| ≤ 1`)**:
For all `1 ≤ R` and `d : ℕ`, `|selbergWeight R d| ≤ 1`. -/
theorem abs_selbergWeight_le_one {R : ℕ} (hR : 1 ≤ R) (d : ℕ) :
    |selbergWeight R d| ≤ 1 := by
  by_cases hd_mem : d ∈ (Finset.Icc 1 R).filter Squarefree
  · have hd_filt := Finset.mem_filter.mp hd_mem
    have hd_icc := Finset.mem_Icc.mp hd_filt.1
    have hd1 : 1 ≤ d := hd_icc.1
    have hdR : d ≤ R := hd_icc.2
    have hd_sq : Squarefree d := hd_filt.2
    have hJ_pos : 0 < selbergSumJ R := by linarith [(selbergSumJ_ge_one_and_log_le hR).1]
    set M_d : Finset ℕ := (Finset.Icc 1 (R / d)).filter (fun m ↦ Squarefree m ∧ Nat.Coprime d m)
    have hfilt_eq :
        (Finset.Icc 1 (R / d)).filter (fun m ↦ Squarefree (d * m)) = M_d := by
      ext m
      simp only [M_d, Finset.mem_filter, Nat.squarefree_mul_iff, hd_sq, true_and]
      tauto
    have hT_eq :
        ∑ m ∈ (Finset.Icc 1 (R / d)).filter (fun m ↦ Squarefree (d * m)),
          1 / (Nat.totient (d * m) : ℝ) =
          (1 / (Nat.totient d : ℝ)) * ∑ m ∈ M_d, 1 / (Nat.totient m : ℝ) := by
      rw [hfilt_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hcop : Nat.Coprime d m := (Finset.mem_filter.mp hm).2.2
      rw [Nat.totient_mul hcop, Nat.cast_mul]
      ring
    have hprod_le :
        (d : ℝ) * ∑ m ∈ (Finset.Icc 1 (R / d)).filter (fun m ↦ Squarefree (d * m)),
          1 / (Nat.totient (d * m) : ℝ) ≤ selbergSumJ R := by
      rw [hT_eq, ← mul_assoc, mul_one_div, div_totient_eq_sum_divisors_inv_totient hd_sq,
        Finset.sum_mul_sum, ← Finset.sum_product']
      have hrewrite :
          ∑ x ∈ d.divisors ×ˢ M_d,
            (1 / (Nat.totient x.1 : ℝ)) * (1 / (Nat.totient x.2 : ℝ)) =
            ∑ x ∈ d.divisors ×ˢ M_d, 1 / (Nat.totient (x.1 * x.2) : ℝ) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx_mem := Finset.mem_product.mp hx
        have hxg : x.1 ∣ d := Nat.dvd_of_mem_divisors hx_mem.1
        have hxm : Nat.Coprime d x.2 := (Finset.mem_filter.mp hx_mem.2).2.2
        have hcop : Nat.Coprime x.1 x.2 := hxm.coprime_dvd_left hxg
        rw [Nat.totient_mul hcop, Nat.cast_mul]
        ring
      rw [hrewrite]
      have hinj : ∀ x₁ ∈ d.divisors ×ˢ M_d, ∀ x₂ ∈ d.divisors ×ˢ M_d,
          x₁.1 * x₁.2 = x₂.1 * x₂.2 → x₁ = x₂ := by
        have hgcd : ∀ x ∈ d.divisors ×ˢ M_d, Nat.gcd (x.1 * x.2) d = x.1 := by
          intro x hx
          have hx_mem := Finset.mem_product.mp hx
          obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors hx_mem.1
          have hxm : Nat.Coprime d x.2 := (Finset.mem_filter.mp hx_mem.2).2.2
          have hcop_km : Nat.Coprime x.2 k :=
            (hxm.coprime_dvd_left ⟨x.1, by rw [hk, mul_comm]⟩).symm
          calc
            Nat.gcd (x.1 * x.2) d = Nat.gcd (x.1 * x.2) (x.1 * k) := by rw [hk]
            _ = x.1 * Nat.gcd x.2 k := Nat.gcd_mul_left x.1 x.2 k
            _ = x.1 * 1 := by rw [hcop_km.gcd_eq_one]
            _ = x.1 := mul_one x.1
        intro x₁ hx₁ x₂ hx₂ hmul
        have hg12 : x₁.1 = x₂.1 := by
          rw [← hgcd x₁ hx₁, ← hgcd x₂ hx₂, hmul]
        have hx1_pos : 0 < x₁.1 := Nat.pos_of_mem_divisors (Finset.mem_product.mp hx₁).1
        have hm12 : x₁.2 = x₂.2 := by
          rw [hg12] at hmul
          exact Nat.eq_of_mul_eq_mul_left (hg12 ▸ hx1_pos) hmul
        exact Prod.ext hg12 hm12
      have hsub :
          (d.divisors ×ˢ M_d).image (fun x : ℕ × ℕ ↦ x.1 * x.2) ⊆
            (Finset.Icc 1 R).filter Squarefree := by
        intro n hn
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
        have hx_mem := Finset.mem_product.mp hx
        have hx1_pos : 0 < x.1 := Nat.pos_of_mem_divisors hx_mem.1
        have hx1_dvd : x.1 ∣ d := Nat.dvd_of_mem_divisors hx_mem.1
        have hx1_le : x.1 ≤ d := Nat.le_of_dvd (by omega) hx1_dvd
        have hx2_filt := Finset.mem_filter.mp hx_mem.2
        have hx2_icc := Finset.mem_Icc.mp hx2_filt.1
        have hx2_sq : Squarefree x.2 := hx2_filt.2.1
        have hxm : Nat.Coprime d x.2 := hx2_filt.2.2
        have hcop : Nat.Coprime x.1 x.2 := hxm.coprime_dvd_left hx1_dvd
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hx1_pos hx2_icc.1, ?_⟩, ?_⟩
        · exact (Nat.mul_le_mul hx1_le hx2_icc.2).trans (Nat.mul_div_le R d)
        · exact Nat.squarefree_mul_iff.mpr ⟨hcop, hd_sq.squarefree_of_dvd hx1_dvd, hx2_sq⟩
      rw [← Finset.sum_image (f := fun n ↦ 1 / (Nat.totient n : ℝ)) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    rw [selbergWeight, ite_eq_left hd_mem]
    set T := ∑ m ∈ (Finset.Icc 1 (R / d)).filter (fun m ↦ Squarefree (d * m)),
      1 / (Nat.totient (d * m) : ℝ)
    have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hfact :
        ((d : ℝ) * (ArithmeticFunction.moebius d : ℝ) / selbergSumJ R) * T =
          (ArithmeticFunction.moebius d : ℝ) * (((d : ℝ) * T) / selbergSumJ R) := by
      ring
    rw [hfact, abs_mul]
    have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    have hratio_nonneg : 0 ≤ ((d : ℝ) * T) / selbergSumJ R := by
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg d) hT_nonneg) hJ_pos.le
    have hratio_le : |((d : ℝ) * T) / selbergSumJ R| ≤ 1 := by
      rw [abs_of_nonneg hratio_nonneg, div_le_one hJ_pos]
      exact hprod_le
    nlinarith [abs_nonneg (ArithmeticFunction.moebius d : ℝ),
      abs_nonneg (((d : ℝ) * T) / selbergSumJ R)]
  · rw [selbergWeight, ite_eq_right hd_mem]
    norm_num

private lemma sum_selbergWeight_div_eq_of_mem {R r : ℕ}
    (hr : r ∈ (Finset.Icc 1 R).filter Squarefree) :
    ∑ a ∈ (Finset.Icc 1 R).filter Squarefree,
      (if r ∣ a then selbergWeight R a / (a : ℝ) else 0) =
      (ArithmeticFunction.moebius r : ℝ) / (selbergSumJ R * (Nat.totient r : ℝ)) := by
  have hr_filt := Finset.mem_filter.mp hr
  have hr_icc := Finset.mem_Icc.mp hr_filt.1
  have hr_pos : 0 < r := by omega
  have hrR : r ≤ R := hr_icc.2
  have hr_sq : Squarefree r := hr_filt.2
  set S : Finset ℕ := (Finset.Icc 1 R).filter Squarefree
  set K_r : Finset ℕ := (Finset.Icc 1 (R / r)).filter (fun k ↦ Squarefree (r * k))
  have h1 :
      ∑ a ∈ S, (if r ∣ a then selbergWeight R a / (a : ℝ) else 0) =
        ∑ a ∈ S.filter (r ∣ ·), selbergWeight R a / (a : ℝ) := by
    rw [← Finset.sum_filter]
  have h2 :
      ∑ a ∈ S.filter (r ∣ ·), selbergWeight R a / (a : ℝ) =
        ∑ k ∈ K_r, selbergWeight R (r * k) / ((r * k : ℕ) : ℝ) := by
    refine (Finset.sum_bij (fun k _ ↦ r * k) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro k hk
      have hk_filt := Finset.mem_filter.mp hk
      have hk_icc := Finset.mem_Icc.mp hk_filt.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact Nat.mul_pos hr_pos hk_icc.1
      · exact (Nat.mul_le_mul_left r hk_icc.2).trans (Nat.mul_div_le R r)
      · exact hk_filt.2
      · exact dvd_mul_right r k
    · intro k₁ _ k₂ _ hmul
      exact Nat.eq_of_mul_eq_mul_left hr_pos hmul
    · intro a ha
      have ha_filt := Finset.mem_filter.mp ha
      have ha_S := Finset.mem_filter.mp ha_filt.1
      have ha_icc := Finset.mem_Icc.mp ha_S.1
      have hdvd : r ∣ a := ha_filt.2
      refine ⟨a / r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hr_pos
      · exact Nat.div_le_div_right ha_icc.2
      · rw [Nat.mul_div_cancel' hdvd]
        exact ha_S.2
      · exact Nat.mul_div_cancel' hdvd
  have h3 :
      ∑ k ∈ K_r, selbergWeight R (r * k) / ((r * k : ℕ) : ℝ) =
        ((ArithmeticFunction.moebius r : ℝ) / selbergSumJ R) *
          ∑ k ∈ K_r, ∑ m ∈ (Finset.Icc 1 ((R / r) / k)).filter (fun m ↦ Squarefree (r * k * m)),
            (ArithmeticFunction.moebius k : ℝ) / (Nat.totient (r * k * m) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_filt := Finset.mem_filter.mp hk
    have hk_icc := Finset.mem_Icc.mp hk_filt.1
    have hk_pos : 0 < k := by omega
    have hrk_mem : r * k ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr_pos hk_pos, ?_⟩, hk_filt.2⟩
      exact (Nat.mul_le_mul_left r hk_icc.2).trans (Nat.mul_div_le R r)
    have hcop_rk : Nat.Coprime r k := Nat.coprime_of_squarefree_mul hk_filt.2
    have hμ_rk : ArithmeticFunction.moebius (r * k) =
        ArithmeticFunction.moebius r * ArithmeticFunction.moebius k :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_rk
    have hrk_ne : ((r * k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hr_pos hk_pos).ne'
    rw [selbergWeight, ite_eq_left hrk_mem, hμ_rk, Int.cast_mul, Nat.div_div_eq_div_mul]
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    push_cast
    field_simp [hrk_ne]
  have h4 :
      ∑ k ∈ K_r, ∑ m ∈ (Finset.Icc 1 ((R / r) / k)).filter (fun m ↦ Squarefree (r * k * m)),
        (ArithmeticFunction.moebius k : ℝ) / (Nat.totient (r * k * m) : ℝ) =
        ∑ n ∈ K_r, ∑ k ∈ n.divisors,
          (ArithmeticFunction.moebius k : ℝ) / (Nat.totient (r * n) : ℝ) := by
    trans ∑ p ∈ K_r.sigma (fun k ↦ (Finset.Icc 1 ((R / r) / k)).filter (fun m ↦ Squarefree (r * k * m))),
        (ArithmeticFunction.moebius p.1 : ℝ) / (Nat.totient (r * p.1 * p.2) : ℝ)
    · exact Finset.sum_sigma' K_r _
        (fun k m ↦ (ArithmeticFunction.moebius k : ℝ) / (Nat.totient (r * k * m) : ℝ))
    trans ∑ q ∈ K_r.sigma Nat.divisors,
        (ArithmeticFunction.moebius q.2 : ℝ) / (Nat.totient (r * q.1) : ℝ)
    swap
    · exact (Finset.sum_sigma' K_r Nat.divisors
        (fun n k ↦ (ArithmeticFunction.moebius k : ℝ) / (Nat.totient (r * n) : ℝ))).symm
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      have hp_mem := Finset.mem_sigma.mp hp
      have hk_filt := Finset.mem_filter.mp hp_mem.1
      have hk_icc := Finset.mem_Icc.mp hk_filt.1
      have hm_filt := Finset.mem_filter.mp hp_mem.2
      have hm_icc := Finset.mem_Icc.mp hm_filt.1
      have hprod_pos : 0 < p.1 * p.2 := Nat.mul_pos hk_icc.1 hm_icc.1
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprod_pos, ?_⟩, ?_⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, hprod_pos.ne'⟩⟩
      · exact (Nat.mul_le_mul_left p.1 hm_icc.2).trans (Nat.mul_div_le (R / r) p.1)
      · simpa [mul_assoc] using hm_filt.2
    · intro p₁ _ p₂ _ hp
      have hfst : p₁.1 * p₁.2 = p₂.1 * p₂.2 := congr_arg Sigma.fst hp
      have hsnd : p₁.1 = p₂.1 := congr_arg Sigma.snd hp
      rcases p₁ with ⟨k₁, m₁⟩
      rcases p₂ with ⟨k₂, m₂⟩
      dsimp at hfst hsnd
      subst hsnd
      have hk_pos : 0 < k₁ := by
        exact Nat.pos_of_ne_zero (fun h ↦ by simp_all)
      have hm : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left hk_pos hfst
      subst hm
      rfl
    · intro q hq
      have hq_mem := Finset.mem_sigma.mp hq
      have hn_filt := Finset.mem_filter.mp hq_mem.1
      have hn_icc := Finset.mem_Icc.mp hn_filt.1
      have hk_dvd : q.2 ∣ q.1 := Nat.dvd_of_mem_divisors hq_mem.2
      have hk_pos : 0 < q.2 := Nat.pos_of_mem_divisors hq_mem.2
      have hk_le : q.2 ≤ q.1 := Nat.le_of_dvd hn_icc.1 hk_dvd
      have hm_pos : 0 < q.1 / q.2 := Nat.div_pos hk_le hk_pos
      have hm_le : q.1 / q.2 ≤ (R / r) / q.2 := Nat.div_le_div_right hn_icc.2
      have hrn_sq : Squarefree (r * q.1) := hn_filt.2
      have hrk_sq : Squarefree (r * q.2) :=
        hrn_sq.squarefree_of_dvd (Nat.mul_dvd_mul_left r hk_dvd)
      have hrkm_sq : Squarefree (r * q.2 * (q.1 / q.2)) := by
        rw [mul_assoc, Nat.mul_div_cancel' hk_dvd]
        exact hrn_sq
      refine ⟨⟨q.2, q.1 / q.2⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le.trans hn_icc.2⟩, hrk_sq⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hrkm_sq⟩
      · ext
        · exact Nat.mul_div_cancel' hk_dvd
        · rfl
    · intro p _
      simp [mul_assoc]
  have h5 :
      ∑ n ∈ K_r, ∑ k ∈ n.divisors,
        (ArithmeticFunction.moebius k : ℝ) / (Nat.totient (r * n) : ℝ) =
        1 / (Nat.totient r : ℝ) := by
    have h1_Kr : 1 ∈ K_r := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_pos hrR hr_pos⟩, ?_⟩
      simpa using hr_sq
    have hsingle :
        ∑ n ∈ K_r, ∑ k ∈ n.divisors,
          (ArithmeticFunction.moebius k : ℝ) / (Nat.totient (r * n) : ℝ) =
          ∑ k ∈ (1 : ℕ).divisors,
            (ArithmeticFunction.moebius k : ℝ) / (Nat.totient (r * 1) : ℝ) := by
      refine Finset.sum_eq_single_of_mem 1 h1_Kr fun n _ hn1 ↦ ?_
      rw [← Finset.sum_div]
      have hmu_sum : ∑ k ∈ n.divisors, ArithmeticFunction.moebius k = 0 := by
        rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
          ArithmeticFunction.one_apply, ite_eq_right hn1]
      have hmu_real : ∑ k ∈ n.divisors, (ArithmeticFunction.moebius k : ℝ) = 0 := by
        exact_mod_cast hmu_sum
      rw [hmu_real, zero_div]
    rw [hsingle]
    simp
  rw [h1, h2, h3, h4, h5]
  ring

/-- **T126.4 (Exact Selberg Quadratic Form Diagonalization & `1 / log R` Bound)**:
For all `2 ≤ R`, `∑_{a₁, a₂ ∈ Icc 1 R} λ_{a₁} λ_{a₂} / lcm(a₁, a₂) = 1 / selbergSumJ R ≤ 1 / Real.log R`. -/
theorem sum_selbergWeight_div_lcm_eq_and_le_inv_log {R : ℕ} (hR : 2 ≤ R) :
    (∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
      selbergWeight R a₁ * selbergWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ)) =
      1 / selbergSumJ R ∧
    1 / selbergSumJ R ≤ 1 / Real.log (R : ℝ) := by
  have hR1 : 1 ≤ R := by omega
  have hJ_bounds := selbergSumJ_ge_one_and_log_le hR1
  have hJ_pos : 0 < selbergSumJ R := by linarith [hJ_bounds.1]
  have hlog_pos : 0 < Real.log (R : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hle : 1 / selbergSumJ R ≤ 1 / Real.log (R : ℝ) :=
    one_div_le_one_div_of_le hlog_pos hJ_bounds.2
  refine ⟨?_, hle⟩
  set S : Finset ℕ := (Finset.Icc 1 R).filter Squarefree
  have hsub : S ⊆ Finset.Icc 1 R := Finset.filter_subset _ _
  have hres1 :
      ∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
        selbergWeight R a₁ * selbergWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ) =
        ∑ a₁ ∈ S, ∑ a₂ ∈ Finset.Icc 1 R,
          selbergWeight R a₁ * selbergWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ) := by
    refine (Finset.sum_subset hsub fun a₁ _ ha₁ ↦ ?_).symm
    have hw : selbergWeight R a₁ = 0 := by rw [selbergWeight, ite_eq_right ha₁]
    simp [hw]
  have hres2 :
      ∑ a₁ ∈ S, ∑ a₂ ∈ Finset.Icc 1 R,
        selbergWeight R a₁ * selbergWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ) =
        ∑ a₁ ∈ S, ∑ a₂ ∈ S,
          selbergWeight R a₁ * selbergWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ) := by
    refine Finset.sum_congr rfl fun a₁ _ ↦ (Finset.sum_subset hsub fun a₂ _ ha₂ ↦ ?_).symm
    have hw : selbergWeight R a₂ = 0 := by rw [selbergWeight, ite_eq_right ha₂]
    simp [hw]
  have hexpand :
      ∑ a₁ ∈ S, ∑ a₂ ∈ S,
        selbergWeight R a₁ * selbergWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ) =
        ∑ a₁ ∈ S, ∑ a₂ ∈ S, ∑ r ∈ S,
          (Nat.totient r : ℝ) *
            (if r ∣ a₁ then selbergWeight R a₁ / (a₁ : ℝ) else 0) *
            (if r ∣ a₂ then selbergWeight R a₂ / (a₂ : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun a₁ ha₁ ↦ Finset.sum_congr rfl fun a₂ ha₂ ↦ ?_
    have ha1_filt := Finset.mem_filter.mp ha₁
    have ha1_icc := Finset.mem_Icc.mp ha1_filt.1
    have ha1_pos : 0 < a₁ := by omega
    have ha2_filt := Finset.mem_filter.mp ha₂
    have ha2_icc := Finset.mem_Icc.mp ha2_filt.1
    have ha2_pos : 0 < a₂ := by omega
    have ha1_ne : (a₁ : ℝ) ≠ 0 := by exact_mod_cast ha1_pos.ne'
    have ha2_ne : (a₂ : ℝ) ≠ 0 := by exact_mod_cast ha2_pos.ne'
    have hlcm_ne : (Nat.lcm a₁ a₂ : ℝ) ≠ 0 :=
      by exact_mod_cast Nat.lcm_ne_zero ha1_pos.ne' ha2_pos.ne'
    have hgcd_lcm :
        (Nat.gcd a₁ a₂ : ℝ) * (Nat.lcm a₁ a₂ : ℝ) = (a₁ : ℝ) * (a₂ : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm a₁ a₂
    have hdiv_lcm :
        1 / (Nat.lcm a₁ a₂ : ℝ) = (Nat.gcd a₁ a₂ : ℝ) / ((a₁ : ℝ) * (a₂ : ℝ)) := by
      field_simp [ha1_ne, ha2_ne, hlcm_ne]
      linarith [hgcd_lcm]
    have hgcd_sum :
        (Nat.gcd a₁ a₂ : ℝ) =
          ∑ r ∈ S, (if r ∣ a₁ ∧ r ∣ a₂ then (Nat.totient r : ℝ) else 0) := by
      have htot : (Nat.gcd a₁ a₂ : ℝ) = ∑ r ∈ (Nat.gcd a₁ a₂).divisors, (Nat.totient r : ℝ) := by
        exact_mod_cast (Nat.sum_totient (Nat.gcd a₁ a₂)).symm
      rw [htot, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext r
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · intro ⟨⟨hr1, hr2⟩, hgcd0⟩
        have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr1 ha1_pos
        exact ⟨⟨⟨hr_pos, (Nat.le_of_dvd ha1_pos hr1).trans ha1_icc.2⟩,
          ha1_filt.2.squarefree_of_dvd hr1⟩, hr1, hr2⟩
      · intro ⟨_, hr1, hr2⟩
        exact ⟨⟨hr1, hr2⟩, Nat.gcd_ne_zero_left ha1_pos.ne'⟩
    rw [div_eq_mul_one_div, hdiv_lcm, hgcd_sum, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h1 : r ∣ a₁ <;> by_cases h2 : r ∣ a₂ <;> simp [h1, h2]
    ring
  have hswap :
      ∑ a₁ ∈ S, ∑ a₂ ∈ S, ∑ r ∈ S,
        (Nat.totient r : ℝ) *
          (if r ∣ a₁ then selbergWeight R a₁ / (a₁ : ℝ) else 0) *
          (if r ∣ a₂ then selbergWeight R a₂ / (a₂ : ℝ) else 0) =
        ∑ r ∈ S, (Nat.totient r : ℝ) *
          (∑ a ∈ S, if r ∣ a then selbergWeight R a / (a : ℝ) else 0) ^ 2 := by
    calc
      ∑ a₁ ∈ S, ∑ a₂ ∈ S, ∑ r ∈ S,
          (Nat.totient r : ℝ) *
            (if r ∣ a₁ then selbergWeight R a₁ / (a₁ : ℝ) else 0) *
            (if r ∣ a₂ then selbergWeight R a₂ / (a₂ : ℝ) else 0)
        = ∑ a₁ ∈ S, ∑ r ∈ S, ∑ a₂ ∈ S,
            (Nat.totient r : ℝ) *
              (if r ∣ a₁ then selbergWeight R a₁ / (a₁ : ℝ) else 0) *
              (if r ∣ a₂ then selbergWeight R a₂ / (a₂ : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r ∈ S, ∑ a₁ ∈ S, ∑ a₂ ∈ S,
            (Nat.totient r : ℝ) *
              (if r ∣ a₁ then selbergWeight R a₁ / (a₁ : ℝ) else 0) *
              (if r ∣ a₂ then selbergWeight R a₂ / (a₂ : ℝ) else 0) := Finset.sum_comm
      _ = ∑ r ∈ S, (Nat.totient r : ℝ) *
            (∑ a ∈ S, if r ∣ a then selbergWeight R a / (a : ℝ) else 0) ^ 2 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₂ _ ↦ by ring
  rw [hres1, hres2, hexpand, hswap]
  have hdiag :
      ∑ r ∈ S, (Nat.totient r : ℝ) *
        (∑ a ∈ S, if r ∣ a then selbergWeight R a / (a : ℝ) else 0) ^ 2 =
        (1 / selbergSumJ R ^ 2) * selbergSumJ R := by
    symm
    rw [selbergSumJ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [sum_selbergWeight_div_eq_of_mem hr]
    have hr_filt := Finset.mem_filter.mp hr
    have hr_pos : 0 < r := (Finset.mem_Icc.mp hr_filt.1).1
    have hφ_ne : (Nat.totient r : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.totient_pos.mpr hr_pos).ne'
    have hμ_sq : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hr_filt.2
    rw [div_pow, hμ_sq]
    field_simp [hJ_pos.ne', hφ_ne]
    rw [← selbergSumJ, div_self (pow_ne_zero 2 hJ_pos.ne')]
  rw [hdiag]
  field_simp [hJ_pos.ne']

end Andrica
