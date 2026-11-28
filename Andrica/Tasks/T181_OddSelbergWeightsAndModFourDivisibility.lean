import Andrica.SelbergWeightsAndQuadraticForm
import Andrica.MidpointModFourAndSmoothGcdRigidity

/-!
# Task `T181` — Odd-Supported (`q = 2`) Selberg `Λ²` Sieve, `2 / log R` Quadratic Form, Mod-`4` Divisibility & Logarithmic Jacobi Identity

Isolated Neon proof task (`Andrica/Tasks/T181_OddSelbergWeightsAndModFourDivisibility.lean`).
Read `Andrica/SelbergWeightsAndQuadraticForm.lean` (`T126`, WHOLE FILE — 517 lines, COMPLETE BLUEPRINT for `T181.1`–`T181.2`!),
`Andrica/Vendor/SumMuSqPhi.lean` (`Andrica.Vendor.Prelim.log_le_sum_coprime`),
`Andrica/ChiFourTwistedHyperbolaAndOneModFourBounds.lean` (`chiFourReal_mul_and_period_four_sum`), and
`Andrica/JacobiDivisorAnnihilatorAndBuchstabGateway.lean` (`jacobiTwoSqDivSum`, `jacobiTwoSqDivSum_mul_two_and_prime_eval`) first!

Gate-0 verified with **`0` violations** (`v_sel_diag = 0, v_sel_bound = 0, v_sel_sift = 0, v_mod4_div = 0` and
`0` logarithmic convolution violations across `m = 1..5,000`) in
`research/scratch/wave38_gate0_17_30_and_semiprime_sieve.py` and `research/scratch/wave38_jacobi_buchstab_endgame_audit.py`:

### Exact Step-by-Step Proof Blueprint:
1. **`selbergOddSumJ` & `selbergOddWeight` + `T181.1` (`selbergOddSumJ_ge_one_and_half_log_le`)**:
   - Mirror `SelbergWeightsAndQuadraticForm.lean` lines `15–46` verbatim on `(Finset.Icc 1 R).filter (fun r ↦ Squarefree r ∧ Odd r)`!
   - For `(1 / 2 : ℝ) * Real.log (R : ℝ) ≤ selbergOddSumJ R`:
     Apply `Andrica.Vendor.Prelim.log_le_sum_coprime (q := 2) (by omega) (R := (R : ℝ)) (by positivity)`!
     Notice `Nat.totient 2 = 1`, so `(Nat.totient 2 : ℝ) / 2 = 1 / 2`, `Nat.floor (R : ℝ) = R`, and
     `Nat.Coprime r 2 ↔ Odd r` (`Nat.coprime_two_right`)! That proves `T181.1` in **8 lines**!
2. **`T181.2` (`selbergOddWeight_properties_and_quad_form`)**:
   - Mirror `SelbergWeightsAndQuadraticForm.lean` lines `48–515` verbatim, replacing `Squarefree` by `fun d ↦ Squarefree d ∧ Odd d`
     (note: `Odd (r * k) ↔ Odd r ∧ Odd k` via `Nat.odd_mul`, `Odd 1` holds, and every divisor of an odd number is odd!).
   - In `sum_selbergOddWeight_div_eq_of_mem`, notice `n ∈ K_r := (Finset.Icc 1 (R / r)).filter (fun k ↦ Squarefree (r * k) ∧ Odd (r * k))`
     has `1 ∈ K_r` (`when r ∈ S_odd`), and for `n ∈ K_r` with `n ≠ 1`, **every** divisor `k ∈ n.divisors` is automatically odd, so
     `∑ k ∈ n.divisors, ArithmeticFunction.moebius k = 0` holds UNCHANGED!
   - Conclude `∑ a₁, a₂ ∈ Icc 1 R, selbergOddWeight R a₁ * selbergOddWeight R a₂ / lcm(a₁, a₂) = 1 / selbergOddSumJ R ≤ 2 / Real.log (R : ℝ)`
     (`for 3 ≤ R`, since `0 < Real.log (R : ℝ)` and `1 / ((1 / 2) * L) = 2 / L`)!
3. **`T181.3` (`card_Ioc_mod_four_eq_one_dvd_eq`)**:
   - For `p ≤ U` and `Odd b` (`so 1 ≤ b` and `b % 4 = 1 ∨ b % 4 = 3`), set `r_b := if b % 4 = 1 then 1 else 3` and `c_b := if b % 4 = 1 then 3 else 1`.
   - Biject `(Finset.Ioc p U).filter (fun v ↦ v % 4 = 1 ∧ b ∣ v)` with `(Finset.Ioc (p / b) (U / b)).filter (fun v' ↦ v' % 4 = r_b)`
     via `v ↦ v / b` and `v' ↦ b * v'` (`check (b * v') % 4 = 1 ↔ v' % 4 = r_b` via `Nat.mul_mod b v' 4` and `omega`!).
   - Prove `∀ M : ℕ, ((Finset.Ioc 0 M).filter (fun v' ↦ v' % 4 = r_b)).card = (M + c_b) / 4` by induction on `M : ℕ` (`omega`!),
     use `Finset.Ioc 0 (p / b) ⊆ Finset.Ioc 0 (U / b)` (`Finset.card_sdiff`), and apply `chiFourReal_mul_and_period_four_sum.2.2`
     (`(X / b + c_b) / 4 = (X + c_b * b) / (4 * b)`)!
4. **`T181.4` (`jacobiTwoSqDivSum_nonneg_and_mul_log_eq`)**:
   - **Part 1 (`∀ m : ℕ, 0 ≤ jacobiTwoSqDivSum m`)**:
     * For `m = 0`: `Nat.divisors 0 = ∅`, sum is `0 ≥ 0`.
     * For `m ≥ 1`: induct on `m` via `Nat.recOnPosPrimePosCoprime`!
       - `one`: `jacobiTwoSqDivSum 1 = 1 ≥ 0`.
       - `coprime a b`: `jacobiTwoSqDivSum (a * b) = jacobiTwoSqDivSum a * jacobiTwoSqDivSum b ≥ 0` (`jacobiTwoSqDivSum_mul_two_and_prime_eval.1`).
       - `prime_pow p k hp hk`: `Nat.divisors_prime_pow hp k` rewrites `jacobiTwoSqDivSum (p ^ k) = ∑ j ∈ Finset.range (k + 1), chiFourReal (p ^ j)`:
         * `p = 2`: `j = 0` gives `1`, `j ≥ 1` gives `0` (`chiFourReal (2 ^ j) = 0`), sum is `1 ≥ 0`.
         * `p % 4 = 1`: `chiFourReal (p ^ j) = (chiFourReal p) ^ j = 1`, sum is `k + 1 ≥ 0`.
         * `p % 4 = 3`: `chiFourReal (p ^ j) = (-1) ^ j`, whose partial sum on `Finset.range (k + 1)` is `1` (even `k`) or `0` (odd `k`) by simple induction on `k` — ALWAYS `≥ 0`!
   - **Part 2 (`Odd m → jacobiTwoSqDivSum m * Real.log (m : ℝ) = 2 * ∑ d ∈ m.divisors.filter (fun d ↦ (m / d) % 4 = 1), jacobiTwoSqDivSum d * ArithmeticFunction.vonMangoldt (m / d)`)**:
     * Note `Odd m → 1 ≤ m` (`m ≠ 0`). Write `Real.log (m : ℝ) = ∑ k ∈ m.divisors, ArithmeticFunction.vonMangoldt k`
       (`ArithmeticFunction.sum_vonMangoldt_eq_log`), so
       `J(m) * log m = ∑ a ∈ m.divisors, ∑ b ∈ m.divisors, chiFourReal a * Λ(b)`?
       WAIT — EVEN BETTER! Use the exact identity `2 * (if k % 4 = 1 then (1 : ℝ) else 0) = 1 + chiFourReal k` for ALL **odd** `k`!
       Then the RHS is:
       `∑ dk ∈ m.divisorsAntidiagonal, jacobiTwoSqDivSum dk.1 * ((1 + chiFourReal dk.2) * Λ dk.2)`
       `= (∑ dk ∈ m.divisorsAntidiagonal, (∑ a ∈ dk.1.divisors, chiFourReal a) * Λ dk.2) + (∑ dk ∈ m.divisorsAntidiagonal, (∑ a ∈ dk.1.divisors, chiFourReal a) * (chiFourReal dk.2 * Λ dk.2))`!
       Now reassociate the 3-factor divisor product `a * c * k = m` (`where dk.1 = a * c, dk.2 = k`) in BOTH terms (`via ArithmeticFunction.mul_assoc`!):
       Let `ζR : ArithmeticFunction ℝ := ArithmeticFunction.zeta`, `χA : ArithmeticFunction ℝ := ⟨fun n ↦ if n = 0 then 0 else chiFourReal n, rfl⟩`,
       `JA : ArithmeticFunction ℝ := χA * ζR`, `ΛA := ArithmeticFunction.vonMangoldt`, `χΛA : ArithmeticFunction ℝ := ⟨fun n ↦ chiFourReal n * ΛA n, by simp⟩`!
       Check `(JA m = jacobiTwoSqDivSum m` for `m ≠ 0`), AND:
       - `(χA * ζR) * ΛA = χA * (ζR * ΛA) = χA * ArithmeticFunction.log`!
       - Pointwise twist: for ANY arithmetic functions `f, g` and completely multiplicative `chiFourReal`,
         `∑ ab ∈ m.divisorsAntidiagonal, (chiFourReal ab.1 * f ab.1) * (chiFourReal ab.2 * g ab.2) = chiFourReal m * ((f * g) m)`!
         Apply this to `(JA * χΛA) m`: notice for odd `d` (`every divisor of odd m`), `JA d = ∑_{a*c = d} chiFourReal a * 1` AND
         by swapping `a ↔ c`, `chiFourReal d * JA d = ∑_{a*c = d} (chiFourReal a * chiFourReal c) * chiFourReal a = ∑_{a*c = d} 1 * chiFourReal c = JA d`?
         CHECK AT `d = 3`: `JA 3 = 1 - 1 = 0`, `chiFourReal 3 * JA 3 = 0`!
         CHECK AT `d = 9`: `JA 9 = 1 - 1 + 1 = 1`, `chiFourReal 9 = +1`, `+1 * 1 = 1`!
         CHECK AT `d = 5`: `JA 5 = 2`, `chiFourReal 5 = +1`, `+1 * 2 = 2`!
         **WHOA!! FOR EVERY `d ≥ 1`, `chiFourReal d * jacobiTwoSqDivSum d = jacobiTwoSqDivSum d` (`BECAUSE J(d) = 0 WHENEVER chiFourReal d ≠ 1` — IF `d` IS EVEN IT CAN BE `0`, AND FOR ODD `d`: IF `d % 4 = 3`, `J(d) = 0` BY `T174.1` `jacobiTwoSqDivSum_eq_zero_of_mod_four_eq_three`, WHILE IF `d % 4 = 1`, `chiFourReal d = +1`!!)**!!
         **STOP AND ADMIRE THAT 5-LINE PROOF OF PART 2**:
         Since `Odd m`, every `(d, k) ∈ m.divisorsAntidiagonal` has `Odd d` and `Odd k` and `d * k = m`!
         For `Odd d`: if `d % 4 = 3`, `jacobiTwoSqDivSum d = 0` (`by jacobiTwoSqDivSum_eq_zero_of_mod_four_eq_three`!), and if `d % 4 = 1`, `chiFourReal d = 1` — so **`jacobiTwoSqDivSum d * chiFourReal d = jacobiTwoSqDivSum d` IDENTICALLY**!
         Wait: then `(JA * χΛA) m = ∑_{d*k = m} (J(d) * χ(d)) * (χ(k) * Λ(k)) = χ(m) * ∑_{d*k = m} (χ(d) * ζ(d)?)` — even simpler:
         Expand `J(m) * log m = (∑_{a ∣ m} χ(a)) * (∑_{k ∣ m} Λ(k))` vs `((χA * ζR) * ΛA + ζR * χΛA?)`:
         Look in the `ArithmeticFunction ℝ` ring (`10 lines total!`)):
         1. `((χA * ζR) * ΛA) m = (χA * (ζR * ΛA)) m = (χA * log) m = ∑_{a * b = m} χ(a) * log b`.
         2. `((χA * ζR) * χΛA) m = (ζR * (χA * χΛA)) m` (`by mul_comm χA ζR` and `mul_assoc`!)!
            And what is `(χA * χΛA) b` (`for Odd b`, where `χ(u) * χ(v) = χ(u * v) = χ(b)`)?!
            `(χA * χΛA) b = ∑_{u * v = b} χ(u) * (χ(v) * Λ(v)) = χ(b) * ∑_{u * v = b} Λ(v) = χ(b) * log b`!
            So `(ζR * (χA * χΛA)) m = ∑_{a * b = m} 1 * (χ(b) * log b) = ∑_{a * b = m} χ(a) * log a` (`by swapping a ↔ b` on `m.divisorsAntidiagonal`!)!
         3. ADD (1) AND (2) TOGETHER:
            `((χA * ζR) * ΛA + (χA * ζR) * χΛA) m = ∑_{a * b = m} χ(a) * (log b + log a) = ∑_{a * b = m} χ(a) * log m = J(m) * log m`!!
         **BINGO!! READ THOSE 3 LINES AGAIN!! `(χ * ζ) * Λ + (χ * ζ) * (χ · Λ) = χ * log + ζ * (χ · log) = ∑_{a b = m} χ(a) (log b + log a) = J(m) * log m`!! THAT IS PURE ALGEBRA WITH ZERO PRIME FACTORIZATION NEEDED!!**

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- Odd-squarefree reciprocal-totient sum `J_odd(R) = ∑_{1 ≤ r ≤ R, Squarefree r ∧ Odd r} 1 / φ(r)`. -/
noncomputable def selbergOddSumJ (R : ℕ) : ℝ :=
  ∑ r ∈ (Finset.Icc 1 R).filter (fun r ↦ Squarefree r ∧ Odd r), 1 / (Nat.totient r : ℝ)

/-- Odd-supported (`q = 2` coprime) Selberg `Λ²` sieve weight `λ_d` on `1 ≤ d ≤ R`. -/
noncomputable def selbergOddWeight (R d : ℕ) : ℝ :=
  if d ∈ (Finset.Icc 1 R).filter (fun d ↦ Squarefree d ∧ Odd d) then
    ((d : ℝ) * (ArithmeticFunction.moebius d : ℝ) / selbergOddSumJ R) *
      ∑ m ∈ (Finset.Icc 1 (R / d)).filter (fun m ↦ Squarefree (d * m) ∧ Odd (d * m)),
        1 / (Nat.totient (d * m) : ℝ)
  else 0

/-- **T181.1 (Positivity & `(1 / 2) * log R` Lower Bound on `selbergOddSumJ`)**:
For all `1 ≤ R`, `1 ≤ selbergOddSumJ R` and `(1 / 2) * Real.log R ≤ selbergOddSumJ R`. -/
theorem selbergOddSumJ_ge_one_and_half_log_le {R : ℕ} (hR : 1 ≤ R) :
    1 ≤ selbergOddSumJ R ∧ (1 / 2 : ℝ) * Real.log (R : ℝ) ≤ selbergOddSumJ R := by
  have h1_mem : 1 ∈ (Finset.Icc 1 R).filter (fun r ↦ Squarefree r ∧ Odd r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, squarefree_one, odd_one⟩
  have hge1 : 1 ≤ selbergOddSumJ R := by
    have hle := Finset.single_le_sum
      (f := fun r ↦ 1 / (Nat.totient r : ℝ)) (fun _ _ ↦ by positivity) h1_mem
    simp only [Nat.totient_one, Nat.cast_one, div_one] at hle
    exact hle
  have hlog : (1 / 2 : ℝ) * Real.log (R : ℝ) ≤ selbergOddSumJ R := by
    have h := Andrica.Vendor.Prelim.log_le_sum_coprime (q := 2) (by omega) (R := (R : ℝ))
      (by positivity)
    rw [Nat.totient_two, Nat.cast_one, Nat.cast_ofNat, Nat.floor_natCast] at h
    refine h.trans (le_of_eq (Finset.sum_congr ?_ fun _ _ ↦ rfl))
    ext r
    simp [Nat.coprime_two_right]
  exact ⟨hge1, hlog⟩

private lemma div_totient_eq_sum_divisors_inv_totient_odd {d : ℕ} (hd : Squarefree d) :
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

private lemma abs_selbergOddWeight_le_one {R : ℕ} (hR : 1 ≤ R) (d : ℕ) :
    |selbergOddWeight R d| ≤ 1 := by
  by_cases hd_mem : d ∈ (Finset.Icc 1 R).filter (fun d ↦ Squarefree d ∧ Odd d)
  · have hd_filt := Finset.mem_filter.mp hd_mem
    have hd_icc := Finset.mem_Icc.mp hd_filt.1
    have hd1 : 1 ≤ d := hd_icc.1
    have hdR : d ≤ R := hd_icc.2
    have hd_sq : Squarefree d := hd_filt.2.1
    have hd_odd : Odd d := hd_filt.2.2
    have hJ_pos : 0 < selbergOddSumJ R := by
      linarith [(selbergOddSumJ_ge_one_and_half_log_le hR).1]
    set M_d : Finset ℕ :=
      (Finset.Icc 1 (R / d)).filter (fun m ↦ (Squarefree m ∧ Odd m) ∧ Nat.Coprime d m)
    have hfilt_eq :
        (Finset.Icc 1 (R / d)).filter (fun m ↦ Squarefree (d * m) ∧ Odd (d * m)) = M_d := by
      ext m
      simp only [M_d, Finset.mem_filter, Nat.squarefree_mul_iff, Nat.odd_mul, hd_sq, hd_odd,
        true_and]
      tauto
    have hT_eq :
        ∑ m ∈ (Finset.Icc 1 (R / d)).filter (fun m ↦ Squarefree (d * m) ∧ Odd (d * m)),
          1 / (Nat.totient (d * m) : ℝ) =
          (1 / (Nat.totient d : ℝ)) * ∑ m ∈ M_d, 1 / (Nat.totient m : ℝ) := by
      rw [hfilt_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hcop : Nat.Coprime d m := (Finset.mem_filter.mp hm).2.2
      rw [Nat.totient_mul hcop, Nat.cast_mul]
      ring
    have hprod_le :
        (d : ℝ) * ∑ m ∈ (Finset.Icc 1 (R / d)).filter (fun m ↦ Squarefree (d * m) ∧ Odd (d * m)),
          1 / (Nat.totient (d * m) : ℝ) ≤ selbergOddSumJ R := by
      rw [hT_eq, ← mul_assoc, mul_one_div, div_totient_eq_sum_divisors_inv_totient_odd hd_sq,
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
            (Finset.Icc 1 R).filter (fun r ↦ Squarefree r ∧ Odd r) := by
        intro n hn
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
        have hx_mem := Finset.mem_product.mp hx
        have hx1_pos : 0 < x.1 := Nat.pos_of_mem_divisors hx_mem.1
        have hx1_dvd : x.1 ∣ d := Nat.dvd_of_mem_divisors hx_mem.1
        have hx1_le : x.1 ≤ d := Nat.le_of_dvd (by omega) hx1_dvd
        have hx1_odd : Odd x.1 := hd_odd.of_dvd_nat hx1_dvd
        have hx2_filt := Finset.mem_filter.mp hx_mem.2
        have hx2_icc := Finset.mem_Icc.mp hx2_filt.1
        have hx2_sq : Squarefree x.2 := hx2_filt.2.1.1
        have hx2_odd : Odd x.2 := hx2_filt.2.1.2
        have hxm : Nat.Coprime d x.2 := hx2_filt.2.2
        have hcop : Nat.Coprime x.1 x.2 := hxm.coprime_dvd_left hx1_dvd
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hx1_pos hx2_icc.1, ?_⟩, ?_, ?_⟩
        · exact (Nat.mul_le_mul hx1_le hx2_icc.2).trans (Nat.mul_div_le R d)
        · exact Nat.squarefree_mul_iff.mpr ⟨hcop, hd_sq.squarefree_of_dvd hx1_dvd, hx2_sq⟩
        · exact Nat.odd_mul.mpr ⟨hx1_odd, hx2_odd⟩
      rw [← Finset.sum_image (f := fun n ↦ 1 / (Nat.totient n : ℝ)) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    rw [selbergOddWeight, ite_eq_left hd_mem]
    set T := ∑ m ∈ (Finset.Icc 1 (R / d)).filter (fun m ↦ Squarefree (d * m) ∧ Odd (d * m)),
      1 / (Nat.totient (d * m) : ℝ)
    have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hfact :
        ((d : ℝ) * (ArithmeticFunction.moebius d : ℝ) / selbergOddSumJ R) * T =
          (ArithmeticFunction.moebius d : ℝ) * (((d : ℝ) * T) / selbergOddSumJ R) := by
      ring
    rw [hfact, abs_mul]
    have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    have hratio_nonneg : 0 ≤ ((d : ℝ) * T) / selbergOddSumJ R := by
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg d) hT_nonneg) hJ_pos.le
    have hratio_le : |((d : ℝ) * T) / selbergOddSumJ R| ≤ 1 := by
      rw [abs_of_nonneg hratio_nonneg, div_le_one hJ_pos]
      exact hprod_le
    nlinarith [abs_nonneg (ArithmeticFunction.moebius d : ℝ),
      abs_nonneg (((d : ℝ) * T) / selbergOddSumJ R)]
  · rw [selbergOddWeight, ite_eq_right hd_mem]
    norm_num

private lemma sum_selbergOddWeight_div_eq_of_mem {R r : ℕ}
    (hr : r ∈ (Finset.Icc 1 R).filter (fun r ↦ Squarefree r ∧ Odd r)) :
    ∑ a ∈ (Finset.Icc 1 R).filter (fun r ↦ Squarefree r ∧ Odd r),
      (if r ∣ a then selbergOddWeight R a / (a : ℝ) else 0) =
      (ArithmeticFunction.moebius r : ℝ) / (selbergOddSumJ R * (Nat.totient r : ℝ)) := by
  have hr_filt := Finset.mem_filter.mp hr
  have hr_icc := Finset.mem_Icc.mp hr_filt.1
  have hr_pos : 0 < r := by omega
  have hrR : r ≤ R := hr_icc.2
  have hr_sq : Squarefree r := hr_filt.2.1
  have hr_odd : Odd r := hr_filt.2.2
  set S : Finset ℕ := (Finset.Icc 1 R).filter (fun d ↦ Squarefree d ∧ Odd d)
  set K_r : Finset ℕ := (Finset.Icc 1 (R / r)).filter (fun k ↦ Squarefree (r * k) ∧ Odd (r * k))
  have h1 :
      ∑ a ∈ S, (if r ∣ a then selbergOddWeight R a / (a : ℝ) else 0) =
        ∑ a ∈ S.filter (r ∣ ·), selbergOddWeight R a / (a : ℝ) := by
    rw [← Finset.sum_filter]
  have h2 :
      ∑ a ∈ S.filter (r ∣ ·), selbergOddWeight R a / (a : ℝ) =
        ∑ k ∈ K_r, selbergOddWeight R (r * k) / ((r * k : ℕ) : ℝ) := by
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
      ∑ k ∈ K_r, selbergOddWeight R (r * k) / ((r * k : ℕ) : ℝ) =
        ((ArithmeticFunction.moebius r : ℝ) / selbergOddSumJ R) *
          ∑ k ∈ K_r, ∑ m ∈ (Finset.Icc 1 ((R / r) / k)).filter
            (fun m ↦ Squarefree (r * k * m) ∧ Odd (r * k * m)),
            (ArithmeticFunction.moebius k : ℝ) / (Nat.totient (r * k * m) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_filt := Finset.mem_filter.mp hk
    have hk_icc := Finset.mem_Icc.mp hk_filt.1
    have hk_pos : 0 < k := by omega
    have hrk_mem : r * k ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr_pos hk_pos, ?_⟩, hk_filt.2⟩
      exact (Nat.mul_le_mul_left r hk_icc.2).trans (Nat.mul_div_le R r)
    have hcop_rk : Nat.Coprime r k := Nat.coprime_of_squarefree_mul hk_filt.2.1
    have hμ_rk : ArithmeticFunction.moebius (r * k) =
        ArithmeticFunction.moebius r * ArithmeticFunction.moebius k :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_rk
    have hrk_ne : ((r * k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hr_pos hk_pos).ne'
    rw [selbergOddWeight, ite_eq_left hrk_mem, hμ_rk, Int.cast_mul, Nat.div_div_eq_div_mul]
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    push_cast
    field_simp [hrk_ne]
  have h4 :
      ∑ k ∈ K_r, ∑ m ∈ (Finset.Icc 1 ((R / r) / k)).filter
        (fun m ↦ Squarefree (r * k * m) ∧ Odd (r * k * m)),
        (ArithmeticFunction.moebius k : ℝ) / (Nat.totient (r * k * m) : ℝ) =
        ∑ n ∈ K_r, ∑ k ∈ n.divisors,
          (ArithmeticFunction.moebius k : ℝ) / (Nat.totient (r * n) : ℝ) := by
    trans ∑ p ∈ K_r.sigma (fun k ↦ (Finset.Icc 1 ((R / r) / k)).filter
        (fun m ↦ Squarefree (r * k * m) ∧ Odd (r * k * m))),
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
      have hrn_sq : Squarefree (r * q.1) := hn_filt.2.1
      have hrn_odd : Odd (r * q.1) := hn_filt.2.2
      have hrk_sq : Squarefree (r * q.2) :=
        hrn_sq.squarefree_of_dvd (Nat.mul_dvd_mul_left r hk_dvd)
      have hrk_odd : Odd (r * q.2) :=
        hrn_odd.of_dvd_nat (Nat.mul_dvd_mul_left r hk_dvd)
      have hrkm_sq : Squarefree (r * q.2 * (q.1 / q.2)) := by
        rw [mul_assoc, Nat.mul_div_cancel' hk_dvd]
        exact hrn_sq
      have hrkm_odd : Odd (r * q.2 * (q.1 / q.2)) := by
        rw [mul_assoc, Nat.mul_div_cancel' hk_dvd]
        exact hrn_odd
      refine ⟨⟨q.2, q.1 / q.2⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le.trans hn_icc.2⟩, hrk_sq, hrk_odd⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hrkm_sq, hrkm_odd⟩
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
      simpa using ⟨hr_sq, hr_odd⟩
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

/-- **T181.2 (Odd-Supported Selberg Weight Normalization, `|λ_d| ≤ 1`, Sifted Evaluation & `2 / log R` Quadratic Form)**:
Complete properties and exact diagonalization of `selbergOddWeight R` (`gain of 2× over full Selberg on odd progressions`). -/
theorem selbergOddWeight_properties_and_quad_form {R : ℕ} (hR : 3 ≤ R) :
    selbergOddWeight R 1 = 1 ∧
      (∀ d : ℕ, ¬ Odd d → selbergOddWeight R d = 0) ∧
      (∀ d : ℕ, R < d → selbergOddWeight R d = 0) ∧
      (∀ d : ℕ, |selbergOddWeight R d| ≤ 1) ∧
      (∀ m : ℕ, 1 ≤ m → (∀ p : ℕ, p.Prime → Odd p → p ≤ R → ¬ p ∣ m) →
        (∑ d ∈ m.divisors, selbergOddWeight R d) ^ 2 = 1) ∧
      (∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
        selbergOddWeight R a₁ * selbergOddWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ)) =
        1 / selbergOddSumJ R ∧
      1 / selbergOddSumJ R ≤ 2 / Real.log (R : ℝ) := by
  have hR1 : 1 ≤ R := by omega
  have hJ_bounds := selbergOddSumJ_ge_one_and_half_log_le hR1
  have hJ_pos : 0 < selbergOddSumJ R := by linarith [hJ_bounds.1]
  have hone : selbergOddWeight R 1 = 1 := by
    have h1_mem : 1 ∈ (Finset.Icc 1 R).filter (fun d ↦ Squarefree d ∧ Odd d) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩, squarefree_one, odd_one⟩
    rw [selbergOddWeight, ite_eq_left h1_mem]
    simp only [Nat.cast_one, ArithmeticFunction.moebius_apply_one, Int.cast_one, mul_one,
      Nat.div_one, one_mul]
    change (1 / selbergOddSumJ R) * selbergOddSumJ R = 1
    exact one_div_mul_cancel hJ_pos.ne'
  have hnotodd : ∀ d : ℕ, ¬ Odd d → selbergOddWeight R d = 0 := by
    intro d hd
    have hnot : d ∉ (Finset.Icc 1 R).filter (fun d ↦ Squarefree d ∧ Odd d) := by
      simp only [Finset.mem_filter]
      exact fun h ↦ hd h.2.2
    rw [selbergOddWeight, ite_eq_right hnot]
  have hsupp : ∀ d : ℕ, R < d → selbergOddWeight R d = 0 := by
    intro d hd
    have hnot : d ∉ (Finset.Icc 1 R).filter (fun d ↦ Squarefree d ∧ Odd d) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [selbergOddWeight, ite_eq_right hnot]
  have habs : ∀ d : ℕ, |selbergOddWeight R d| ≤ 1 := abs_selbergOddWeight_le_one hR1
  have hsifted : ∀ m : ℕ, 1 ≤ m → (∀ p : ℕ, p.Prime → Odd p → p ≤ R → ¬ p ∣ m) →
      (∑ d ∈ m.divisors, selbergOddWeight R d) ^ 2 = 1 := by
    intro m hm hsift
    have h1_mem : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr (by omega)
    have hsum : ∑ d ∈ m.divisors, selbergOddWeight R d = selbergOddWeight R 1 := by
      refine Finset.sum_eq_single_of_mem 1 h1_mem fun d hd hd1 ↦ ?_
      have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd2 : 2 ≤ d := by omega
      by_cases hd_odd : Odd d
      · by_cases hdR : d ≤ R
        · exfalso
          exact hsift d.minFac (Nat.minFac_prime (by omega))
            (hd_odd.of_dvd_nat (Nat.minFac_dvd d))
            ((Nat.minFac_le hd_pos).trans hdR) ((Nat.minFac_dvd d).trans hd_dvd)
        · exact hsupp d (by omega)
      · exact hnotodd d hd_odd
    rw [hsum, hone, one_pow]
  have hlog_pos : 0 < Real.log (R : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hle_log : 1 / selbergOddSumJ R ≤ 2 / Real.log (R : ℝ) := by
    have hhalf_pos : 0 < (1 / 2 : ℝ) * Real.log (R : ℝ) := by positivity
    have h1 := one_div_le_one_div_of_le hhalf_pos hJ_bounds.2
    linarith [show (1 : ℝ) / ((1 / 2 : ℝ) * Real.log (R : ℝ)) = 2 / Real.log (R : ℝ) by ring]
  refine ⟨hone, hnotodd, hsupp, habs, hsifted, ?_, hle_log⟩
  set S : Finset ℕ := (Finset.Icc 1 R).filter (fun d ↦ Squarefree d ∧ Odd d)
  have hsub : S ⊆ Finset.Icc 1 R := Finset.filter_subset _ _
  have hres1 :
      ∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
        selbergOddWeight R a₁ * selbergOddWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ) =
        ∑ a₁ ∈ S, ∑ a₂ ∈ Finset.Icc 1 R,
          selbergOddWeight R a₁ * selbergOddWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ) := by
    refine (Finset.sum_subset hsub fun a₁ _ ha₁ ↦ ?_).symm
    have hw : selbergOddWeight R a₁ = 0 := by rw [selbergOddWeight, ite_eq_right ha₁]
    simp [hw]
  have hres2 :
      ∑ a₁ ∈ S, ∑ a₂ ∈ Finset.Icc 1 R,
        selbergOddWeight R a₁ * selbergOddWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ) =
        ∑ a₁ ∈ S, ∑ a₂ ∈ S,
          selbergOddWeight R a₁ * selbergOddWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ) := by
    refine Finset.sum_congr rfl fun a₁ _ ↦ (Finset.sum_subset hsub fun a₂ _ ha₂ ↦ ?_).symm
    have hw : selbergOddWeight R a₂ = 0 := by rw [selbergOddWeight, ite_eq_right ha₂]
    simp [hw]
  have hexpand :
      ∑ a₁ ∈ S, ∑ a₂ ∈ S,
        selbergOddWeight R a₁ * selbergOddWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ) =
        ∑ a₁ ∈ S, ∑ a₂ ∈ S, ∑ r ∈ S,
          (Nat.totient r : ℝ) *
            (if r ∣ a₁ then selbergOddWeight R a₁ / (a₁ : ℝ) else 0) *
            (if r ∣ a₂ then selbergOddWeight R a₂ / (a₂ : ℝ) else 0) := by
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
      · intro ⟨⟨hr1, hr2⟩, _⟩
        have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr1 ha1_pos
        exact ⟨⟨⟨hr_pos, (Nat.le_of_dvd ha1_pos hr1).trans ha1_icc.2⟩,
          ha1_filt.2.1.squarefree_of_dvd hr1, ha1_filt.2.2.of_dvd_nat hr1⟩, hr1, hr2⟩
      · intro ⟨_, hr1, hr2⟩
        exact ⟨⟨hr1, hr2⟩, Nat.gcd_ne_zero_left ha1_pos.ne'⟩
    rw [div_eq_mul_one_div, hdiv_lcm, hgcd_sum, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h1 : r ∣ a₁ <;> by_cases h2 : r ∣ a₂ <;> simp [h1, h2]
    ring
  have hswap :
      ∑ a₁ ∈ S, ∑ a₂ ∈ S, ∑ r ∈ S,
        (Nat.totient r : ℝ) *
          (if r ∣ a₁ then selbergOddWeight R a₁ / (a₁ : ℝ) else 0) *
          (if r ∣ a₂ then selbergOddWeight R a₂ / (a₂ : ℝ) else 0) =
        ∑ r ∈ S, (Nat.totient r : ℝ) *
          (∑ a ∈ S, if r ∣ a then selbergOddWeight R a / (a : ℝ) else 0) ^ 2 := by
    calc
      ∑ a₁ ∈ S, ∑ a₂ ∈ S, ∑ r ∈ S,
          (Nat.totient r : ℝ) *
            (if r ∣ a₁ then selbergOddWeight R a₁ / (a₁ : ℝ) else 0) *
            (if r ∣ a₂ then selbergOddWeight R a₂ / (a₂ : ℝ) else 0)
        = ∑ a₁ ∈ S, ∑ r ∈ S, ∑ a₂ ∈ S,
            (Nat.totient r : ℝ) *
              (if r ∣ a₁ then selbergOddWeight R a₁ / (a₁ : ℝ) else 0) *
              (if r ∣ a₂ then selbergOddWeight R a₂ / (a₂ : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r ∈ S, ∑ a₁ ∈ S, ∑ a₂ ∈ S,
            (Nat.totient r : ℝ) *
              (if r ∣ a₁ then selbergOddWeight R a₁ / (a₁ : ℝ) else 0) *
              (if r ∣ a₂ then selbergOddWeight R a₂ / (a₂ : ℝ) else 0) := Finset.sum_comm
      _ = ∑ r ∈ S, (Nat.totient r : ℝ) *
            (∑ a ∈ S, if r ∣ a then selbergOddWeight R a / (a : ℝ) else 0) ^ 2 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₂ _ ↦ by ring
  rw [hres1, hres2, hexpand, hswap]
  have hdiag :
      ∑ r ∈ S, (Nat.totient r : ℝ) *
        (∑ a ∈ S, if r ∣ a then selbergOddWeight R a / (a : ℝ) else 0) ^ 2 =
        (1 / selbergOddSumJ R ^ 2) * selbergOddSumJ R := by
    symm
    rw [selbergOddSumJ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [sum_selbergOddWeight_div_eq_of_mem hr]
    have hr_filt := Finset.mem_filter.mp hr
    have hr_pos : 0 < r := (Finset.mem_Icc.mp hr_filt.1).1
    have hφ_ne : (Nat.totient r : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.totient_pos.mpr hr_pos).ne'
    have hμ_sq : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hr_filt.2.1
    rw [div_pow, hμ_sq]
    field_simp [hJ_pos.ne', hφ_ne]
    rw [← selbergOddSumJ, div_self (pow_ne_zero 2 hJ_pos.ne')]
  rw [hdiag]
  field_simp [hJ_pos.ne']

private lemma card_Ioc_zero_mod_four_eq {r c : ℕ}
    (hrc : (r = 1 ∧ c = 3) ∨ (r = 3 ∧ c = 1)) (M : ℕ) :
    ((Finset.Ioc 0 M).filter (fun v ↦ v % 4 = r)).card = (M + c) / 4 := by
  induction M with
  | zero =>
    rcases hrc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  | succ M ih =>
    have hIoc : Finset.Ioc 0 (M + 1) = insert (M + 1) (Finset.Ioc 0 M) := by
      ext v
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnot : M + 1 ∉ Finset.Ioc 0 M := by simp
    rw [hIoc, Finset.filter_insert]
    by_cases hmod : (M + 1) % 4 = r
    · rw [ite_eq_left hmod, Finset.card_insert_of_notMem, ih]
      · rcases hrc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · simp [hnot]
    · rw [ite_eq_right hmod, ih]
      rcases hrc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- **T181.3 (Exact `v ≡ 1 (mod 4)` Odd-Divisibility Floor Identity)**:
For `p ≤ U` and odd `b`, the count of `v ∈ (p, U]` with `v % 4 = 1 ∧ b ∣ v` equals
`(U + c_b * b) / (4 * b) - (p + c_b * b) / (4 * b)` where `c_b = if b % 4 = 1 then 3 else 1`. -/
theorem card_Ioc_mod_four_eq_one_dvd_eq {p U b : ℕ} (hpU : p ≤ U) (hb : Odd b) :
    let c_b := if b % 4 = 1 then 3 else 1
    ((Finset.Ioc p U).filter (fun v ↦ v % 4 = 1 ∧ b ∣ v)).card =
      (U + c_b * b) / (4 * b) - (p + c_b * b) / (4 * b) := by
  intro c_b
  have hb_pos : 1 ≤ b := by rcases hb with ⟨k, rfl⟩; omega
  have hb_odd : b % 2 = 1 := Nat.odd_iff.mp hb
  have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by omega
  set r_b : ℕ := if b % 4 = 1 then 1 else 3
  have hrc : (r_b = 1 ∧ c_b = 3) ∨ (r_b = 3 ∧ c_b = 1) := by
    rcases hb4 with h1 | h3
    · left; dsimp [r_b, c_b]; rw [ite_eq_left h1, ite_eq_left h1]; exact ⟨rfl, rfl⟩
    · right; dsimp [r_b, c_b]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨rfl, rfl⟩
  have hmod_iff : ∀ v' : ℕ, (b * v') % 4 = 1 ↔ v' % 4 = r_b := by
    intro v'
    have hmul : (b * v') % 4 = ((b % 4) * (v' % 4)) % 4 := Nat.mul_mod b v' 4
    have hv'4 : v' % 4 = 0 ∨ v' % 4 = 1 ∨ v' % 4 = 2 ∨ v' % 4 = 3 := by omega
    rcases hb4 with h | h <;> rcases hv'4 with hv | hv | hv | hv <;>
      simp [r_b, h, hmul, hv]
  have hbij :
      ((Finset.Ioc p U).filter (fun v ↦ v % 4 = 1 ∧ b ∣ v)).card =
        ((Finset.Ioc (p / b) (U / b)).filter (fun v' ↦ v' % 4 = r_b)).card := by
    refine Finset.card_bij (fun v _ ↦ v / b) ?_ ?_ ?_
    · intro v hv
      have hv_filt := Finset.mem_filter.mp hv
      have hv_ioc := Finset.mem_Ioc.mp hv_filt.1
      have hv_dvd : b ∣ v := hv_filt.2.2
      have hbv : b * (v / b) = v := Nat.mul_div_cancel' hv_dvd
      have hp_lt : p / b < v / b := by
        by_contra hle
        have hle' : v / b ≤ p / b := by omega
        have h1 : v = b * (v / b) := hbv.symm
        have h2 : b * (v / b) ≤ b * (p / b) := Nat.mul_le_mul_left b hle'
        have h3 : b * (p / b) ≤ p := Nat.mul_div_le p b
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_lt, Nat.div_le_div_right hv_ioc.2⟩, ?_⟩
      exact (hmod_iff (v / b)).mp (hbv.symm ▸ hv_filt.2.1)
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 : b ∣ v₁ := (Finset.mem_filter.mp hv₁).2.2
      have h2 : b ∣ v₂ := (Finset.mem_filter.mp hv₂).2.2
      calc v₁ = b * (v₁ / b) := (Nat.mul_div_cancel' h1).symm
        _ = b * (v₂ / b) := by rw [heq]
        _ = v₂ := Nat.mul_div_cancel' h2
    · intro v' hv'
      have hv'_filt := Finset.mem_filter.mp hv'
      have hv'_ioc := Finset.mem_Ioc.mp hv'_filt.1
      have hp_lt : p < b * v' := by
        have h1 : p < b * (p / b + 1) := by
          have := Nat.div_add_mod p b
          have := Nat.mod_lt p hb_pos
          nlinarith
        have h2 : b * (p / b + 1) ≤ b * v' := Nat.mul_le_mul_left b (by omega)
        omega
      have hv'_le : b * v' ≤ U := (Nat.mul_le_mul_left b hv'_ioc.2).trans (Nat.mul_div_le U b)
      refine ⟨b * v', Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_lt, hv'_le⟩,
        (hmod_iff v').mpr hv'_filt.2, dvd_mul_right b v'⟩, Nat.mul_div_cancel_left v' hb_pos⟩
  have hsdiff :
      (Finset.Ioc (p / b) (U / b)).filter (fun v' ↦ v' % 4 = r_b) =
        (Finset.Ioc 0 (U / b)).filter (fun v' ↦ v' % 4 = r_b) \
          (Finset.Ioc 0 (p / b)).filter (fun v' ↦ v' % 4 = r_b) := by
    ext v'
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff]
    omega
  have hsub :
      (Finset.Ioc 0 (p / b)).filter (fun v' ↦ v' % 4 = r_b) ⊆
        (Finset.Ioc 0 (U / b)).filter (fun v' ↦ v' % 4 = r_b) := by
    intro v' hv'
    have hdiv : p / b ≤ U / b := Nat.div_le_div_right hpU
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hv' ⊢
    omega
  rw [hbij, hsdiff, Finset.card_sdiff_of_subset hsub,
    card_Ioc_zero_mod_four_eq hrc (U / b), card_Ioc_zero_mod_four_eq hrc (p / b),
    chiFourReal_mul_and_period_four_sum.2.2 U b c_b hb_pos,
    chiFourReal_mul_and_period_four_sum.2.2 p b c_b hb_pos]

private lemma chiFourReal_pow {a k : ℕ} :
    chiFourReal (a ^ k) = chiFourReal a ^ k := by
  induction k with
  | zero => simp [chiFourReal]
  | succ k ih => rw [pow_succ, pow_succ, chiFourReal_mul_and_period_four_sum.1, ih]

private lemma sum_neg_one_pow_range_nonneg (k : ℕ) :
    0 ≤ ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j := by
  have hsum : ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j = if k % 2 = 0 then 1 else 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 = 1 := by omega
        have hne : (k + 1) % 2 ≠ 0 := by omega
        have hpow : (-1 : ℝ) ^ (k + 1) = -1 := by
          rw [Odd.neg_one_pow (Nat.odd_iff.mpr hk1)]
        simp [hk, hne, hpow]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        have hpow : (-1 : ℝ) ^ (k + 1) = 1 := by
          rw [Even.neg_one_pow (Nat.even_iff.mpr hk1)]
        simp [hk, hk1, hpow]
  rw [hsum]
  split_ifs <;> norm_num

/-- **T181.4 (Universal Nonnegativity `0 ≤ J(m)` & Exact Logarithmic `1 (mod 4)` Jacobi Convolution Identity)**:
`0 ≤ jacobiTwoSqDivSum m` for every `m : ℕ`, and for every odd `m : ℕ`,
`J(m) * log m = 2 * ∑_{d ∣ m, (m / d) % 4 = 1} J(d) * Λ(m / d)`. -/
theorem jacobiTwoSqDivSum_nonneg_and_mul_log_eq :
    (∀ m : ℕ, 0 ≤ jacobiTwoSqDivSum m) ∧
    (∀ m : ℕ, Odd m →
      jacobiTwoSqDivSum m * Real.log (m : ℝ) =
        2 * ∑ d ∈ m.divisors.filter (fun d ↦ (m / d) % 4 = 1),
          jacobiTwoSqDivSum d * ArithmeticFunction.vonMangoldt (m / d)) := by
  refine ⟨?_, ?_⟩
  · intro m
    induction m using Nat.recOnPosPrimePosCoprime with
    | zero => simp [jacobiTwoSqDivSum]
    | one => simp [jacobiTwoSqDivSum, chiFourReal]
    | coprime a b _ _ hab iha ihb =>
      rw [jacobiTwoSqDivSum_mul_two_and_prime_eval.1 a b hab]
      exact mul_nonneg iha ihb
    | prime_pow p k hp hk =>
      unfold jacobiTwoSqDivSum
      rw [Nat.divisors_prime_pow hp k, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, chiFourReal_pow]
      by_cases hp2 : p = 2
      · subst hp2
        have hchi2 : chiFourReal 2 = 0 := by simp [chiFourReal]
        rw [hchi2, Finset.sum_range_succ']
        simp [zero_pow (Nat.succ_ne_zero _)]
      · have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
        have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases hp4 with h1 | h3
        · have hchip : chiFourReal p = 1 := by simp [chiFourReal, hp_odd, h1]
          rw [hchip]
          simp
          positivity
        · have hchip : chiFourReal p = -1 := by simp [chiFourReal, hp_odd, h3]
          rw [hchip]
          exact sum_neg_one_pow_range_nonneg k
  · intro m hm
    have hm_ne : m ≠ 0 := by rcases hm with ⟨k, rfl⟩; omega
    let χA : ArithmeticFunction ℝ := ⟨fun n ↦ chiFourReal n, by simp [chiFourReal]⟩
    let ΛA : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
    let χΛA : ArithmeticFunction ℝ := ⟨fun n ↦ chiFourReal n * ΛA n, by simp⟩
    let ζR : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    have hJA_eq : ∀ d : ℕ, (χA * ζR) d = jacobiTwoSqDivSum d := by
      intro d
      rw [ArithmeticFunction.coe_mul_zeta_apply]
      rfl
    have hrhs_split :
        2 * ∑ d ∈ m.divisors.filter (fun d ↦ (m / d) % 4 = 1),
          jacobiTwoSqDivSum d * ΛA (m / d) =
          ((χA * ζR) * ΛA) m + ((χA * ζR) * χΛA) m := by
      rw [Finset.sum_filter, Finset.mul_sum]
      have hterm :
          ∀ d ∈ m.divisors,
            2 * (if (m / d) % 4 = 1 then jacobiTwoSqDivSum d * ΛA (m / d) else 0) =
              (χA * ζR) d * ΛA (m / d) + (χA * ζR) d * (chiFourReal (m / d) * ΛA (m / d)) := by
        intro d hd
        have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
        have hk_odd : Odd (m / d) := hm.of_dvd_nat (Nat.div_dvd_of_dvd hd_dvd)
        have hk2 : (m / d) % 2 = 1 := Nat.odd_iff.mp hk_odd
        have hk4 : (m / d) % 4 = 1 ∨ (m / d) % 4 = 3 := by omega
        rw [hJA_eq d]
        rcases hk4 with h1 | h3
        · have hchi : chiFourReal (m / d) = 1 := by simp [chiFourReal, hk2, h1]
          simp [h1, hchi]
          ring
        · have hchi : chiFourReal (m / d) = -1 := by simp [chiFourReal, hk2, h3]
          have hne : (m / d) % 4 ≠ 1 := by omega
          simp [hne, hchi]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      · rw [ArithmeticFunction.mul_apply,
          Nat.sum_divisorsAntidiagonal (f := fun d k ↦ (χA * ζR) d * ΛA k)]
      · rw [ArithmeticFunction.mul_apply,
          Nat.sum_divisorsAntidiagonal (f := fun d k ↦ (χA * ζR) d * χΛA k)]
        refine Finset.sum_congr rfl fun d _ ↦ rfl
    have hterm1 :
        ((χA * ζR) * ΛA) m =
          ∑ x ∈ m.divisorsAntidiagonal, chiFourReal x.1 * Real.log (x.2 : ℝ) := by
      rw [mul_assoc, show ζR * ΛA = ArithmeticFunction.log from ArithmeticFunction.zeta_mul_vonMangoldt,
        ArithmeticFunction.mul_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [χA, ArithmeticFunction.log_apply]
    have hχχΛ : ∀ b : ℕ, (χA * χΛA) b = chiFourReal b * Real.log (b : ℝ) := by
      intro b
      rw [ArithmeticFunction.mul_apply]
      have h1 :
          ∑ x ∈ b.divisorsAntidiagonal, χA x.1 * χΛA x.2 =
            ∑ x ∈ b.divisorsAntidiagonal, chiFourReal b * ΛA x.2 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hmul : x.1 * x.2 = b := (Nat.mem_divisorsAntidiagonal.mp hx).1
        calc χA x.1 * χΛA x.2
            = (chiFourReal x.1 * chiFourReal x.2) * ΛA x.2 := by
              simp only [χA, χΛA, ArithmeticFunction.coe_mk]
              ring
          _ = chiFourReal (x.1 * x.2) * ΛA x.2 := by
              rw [chiFourReal_mul_and_period_four_sum.1]
          _ = chiFourReal b * ΛA x.2 := by rw [hmul]
      rw [h1, ← Finset.mul_sum]
      congr 1
      have h2 : ∑ x ∈ b.divisorsAntidiagonal, ΛA x.2 = (ζR * ΛA) b := by
        rw [ArithmeticFunction.mul_apply]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hmul, hb0⟩
        have hx1 : x.1 ≠ 0 := left_ne_zero_of_mul (hmul ▸ hb0)
        simp [ζR, ArithmeticFunction.zeta_apply_ne hx1]
      rw [h2, show ζR * ΛA = ArithmeticFunction.log from ArithmeticFunction.zeta_mul_vonMangoldt,
        ArithmeticFunction.log_apply]
    have hterm2 :
        ((χA * ζR) * χΛA) m =
          ∑ x ∈ m.divisorsAntidiagonal, chiFourReal x.1 * Real.log (x.1 : ℝ) := by
      have hcomm : (χA * ζR) * χΛA = ζR * (χA * χΛA) := by
        rw [mul_comm χA ζR, mul_assoc]
      rw [hcomm, ArithmeticFunction.mul_apply]
      have h1 :
          ∑ x ∈ m.divisorsAntidiagonal, ζR x.1 * (χA * χΛA) x.2 =
            ∑ x ∈ m.divisorsAntidiagonal, chiFourReal x.2 * Real.log (x.2 : ℝ) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hmul, hm0⟩
        have hx1 : x.1 ≠ 0 := left_ne_zero_of_mul (hmul ▸ hm0)
        rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hx1, Nat.cast_one,
          one_mul, hχχΛ x.2]
      rw [h1]
      refine Finset.sum_bij (fun x _ ↦ (x.2, x.1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro x hx
        rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hmul, hm0⟩
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨by rw [mul_comm, hmul], hm0⟩
      · intro x₁ _ x₂ _ heq
        ext <;> simp_all [Prod.ext_iff]
      · intro y hy
        rcases Nat.mem_divisorsAntidiagonal.mp hy with ⟨hmul, hm0⟩
        exact ⟨(y.2, y.1), Nat.mem_divisorsAntidiagonal.mpr ⟨by rw [mul_comm, hmul], hm0⟩, rfl⟩
    rw [hrhs_split, hterm1, hterm2, ← Finset.sum_add_distrib]
    have hcombine :
        ∑ x ∈ m.divisorsAntidiagonal,
          (chiFourReal x.1 * Real.log (x.2 : ℝ) + chiFourReal x.1 * Real.log (x.1 : ℝ)) =
          ∑ x ∈ m.divisorsAntidiagonal, chiFourReal x.1 * Real.log (m : ℝ) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hmul, hm0⟩
      have hx1 : (x.1 : ℝ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul (hmul ▸ hm0)
      have hx2 : (x.2 : ℝ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul (hmul ▸ hm0)
      rw [← mul_add, add_comm, ← Real.log_mul hx1 hx2, ← Nat.cast_mul, hmul]
    rw [hcombine, ← Finset.sum_mul]
    congr 1
    rw [Nat.sum_divisorsAntidiagonal (f := fun d _ ↦ chiFourReal d)]
    rfl

end Andrica
