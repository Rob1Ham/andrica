import Andrica.JointModFourFactorizedResonantGateway

/-!
# Task `T183` — Exact `(p/d, h/d)` Fejér-Tent Physical/Spectral Scaling & Composite-Nonpositive Twisted `1 (mod 4)` Identity

Isolated Neon proof task (`Andrica/Tasks/T183_JointModFourTwistedResonantScalingGateway.lean`).
Read `Andrica/GuinandWeil.lean` (`lines 19–100`: `fejerTentWeight`, `fejerTentKernel`, `psiOne_second_diff_eq_sum_fejerTent`)
and `Andrica/JointModFourFactorizedResonantGateway.lean` (`T174`: `fejerTent_one_mod_four_decomp`,
`exists_one_mod_four_joint_factorized_resonant_gateway_of_solvedGRH`) first!

Gate-0 verified with **`0` violations (`v_scale = 0`)** in `research/scratch/wave38_gate0_17_30_and_semiprime_sieve.py`:
Couples `Gateway 1G` (`T174`) directly to finite odd Dirichlet polynomials `c : ℕ → ℝ` (`c 1 = 1`, `c d ≤ 0` for `d ≥ 2`),
which twist `ζ`-zeros by `∑ c_d d^{-ρ₁}` and `L(·, χ_{-4})`-zeros by `∑ c_d χ_{-4}(d) d^{-ρ₄}` while remaining **pointwise `≤ 0`
on 100% of non-prime-power composites**!

### Exact Step-by-Step Proof Blueprint:
1. **`T183.1` (`mul_fejerTentWeight_div_eq`)**:
   For `0 ≤ a`, `0 ≤ h`, `1 ≤ d`, and `k : ℕ`:
   `(d : ℝ) * fejerTentWeight (a / (d : ℝ)) (h / (d : ℝ)) k = fejerTentWeight a h (d * k)`!
   *12-Line Proof*:
   - Unfold `fejerTentWeight`. Since `0 ≤ (d : ℝ)`, use `mul_max_of_nonneg _ _ (Nat.cast_nonneg d)` (`mul_zero`)!
   - Inside `max`: `(d : ℝ) * (h / d - |(k : ℝ) - (a / d + h / d)|) = h - (d : ℝ) * |(k : ℝ) - (a + h) / d|` (`field_simp`).
   - Use `← abs_of_nonneg (Nat.cast_nonneg d)` and `← abs_mul` to rewrite `(d : ℝ) * |(k : ℝ) - (a + h) / d| = |((d * k : ℕ) : ℝ) - (a + h)|`!
2. **`T183.2` (`mul_fejerTentKernel_div_eq_cpow_neg_mul`)**:
   For `0 < a`, `0 < h`, `1 ≤ d`, and `s : ℂ`:
   `(d : ℂ) * fejerTentKernel (a / (d : ℝ)) (h / (d : ℝ)) s = ((d : ℂ) ^ (-s)) * fejerTentKernel a h s`!
   *20-Line Proof*:
   - Helper `hpow : ∀ x : ℝ, 0 < x → ((x / (d : ℝ) : ℝ) : ℂ) ^ (s + 1) = (x : ℂ) ^ (s + 1) * ((d : ℝ) : ℂ) ^ (-(s + 1))`:
     Write `x / (d : ℝ) = x * (d : ℝ)⁻¹` (`both ≥ 0`!), apply `Complex.ofReal_mul` + `Complex.mul_cpow_ofReal_nonneg hx.le (by positivity)`,
     and rewrite `(((d : ℝ)⁻¹ : ℝ) : ℂ) ^ (s + 1) = ((d : ℂ)⁻¹) ^ (s + 1) = (d : ℂ) ^ (-(s + 1))`
     (`check Complex.inv_cpow_eq_ite` — since `(d : ℂ) = ((d : ℝ) : ℂ)` with `0 < (d : ℝ)`, `(d : ℂ).arg = 0 ≠ Real.pi`,
     so `Complex.inv_cpow` / `Complex.cpow_neg` applies cleanly! Or even cleaner: prove `(d : ℂ) ^ (s + 1) * ((x / (d : ℝ) : ℝ) : ℂ) ^ (s + 1) = (x : ℂ) ^ (s + 1)` via `← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg d) (by positivity)` since `(d : ℝ) * (x / (d : ℝ)) = x`, then multiply by `(d : ℂ) ^ (-s)` using `(d : ℂ) ^ (1 : ℂ) * (d : ℂ) ^ (-s) = (d : ℂ) ^ (1 - s)` and `← Complex.cpow_add _ _ hd0`!!
     **CHECK THAT 4-LINE ARGUMENT**:
     For `x > 0` and `d ≥ 1` (`(d : ℂ) ≠ 0`):
     `((d : ℝ) : ℂ) ^ (s + 1) * ((x / (d : ℝ) : ℝ) : ℂ) ^ (s + 1) = (((d : ℝ) * (x / (d : ℝ)) : ℝ) : ℂ) ^ (s + 1) = (x : ℂ) ^ (s + 1)`
     (`by ← Complex.mul_cpow_ofReal_nonneg` + `Complex.ofReal_mul` + `mul_div_cancel₀`)!
     Multiply both sides on the left by `(d : ℂ) ^ (-(s + 1))` (`using ← Complex.cpow_add _ _ hd_ne` so `(d : ℂ) ^ (-(s + 1)) * (d : ℂ) ^ (s + 1) = (d : ℂ) ^ (0 : ℂ) = 1`),
     and note `(d : ℂ) * (d : ℂ) ^ (-(s + 1)) = (d : ℂ) ^ (1 : ℂ) * (d : ℂ) ^ (-(s + 1)) = (d : ℂ) ^ (-s)` (`Complex.cpow_one`, `← Complex.cpow_add`)!!
     ZERO branch-cut `arg` lemmas needed!!).
   - Apply `hpow` at `a + 2 * h`, `a + h`, and `a`, unfold `fejerTentKernel`, and `ring`!
3. **`T183.3` (`twisted_vonMangoldt_conv_prime_and_composite`)**:
   Let `W_c (D₀ : ℕ) (c : ℕ → ℝ) (m : ℕ) : ℝ := ∑ d ∈ (m.divisors.filter (fun d ↦ d ≤ D₀ ∧ Odd d)), c d * ArithmeticFunction.vonMangoldt (m / d)`.
   When `c 1 = 1` and `∀ d : ℕ, 2 ≤ d → c d ≤ 0`:
   - If `m.Prime` and `D₀ < m`, then `W_c D₀ c m = Real.log (m : ℝ)` (`since m.divisors = {1, m}` via `Nat.Prime.divisors`, and `¬ m ≤ D₀`, so only `d = 1` survives with `c 1 * Λ(m) = Real.log m`!).
   - If `¬ IsPrimePow m`, then `W_c D₀ c m ≤ 0` (`for d = 1`, `m / 1 = m` has `Λ(m) = 0` via `ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr`; for `d ∈ m.divisors` with `d ≠ 1`, `2 ≤ d` since `m ≠ 0` — wait: check `m = 0`: `Nat.divisors 0 = ∅`, sum is `0 ≤ 0`! — so `c d ≤ 0` and `0 ≤ Λ(m / d)`, hence every term is `≤ 0`!).
   - For ALL `m : ℕ`, `W_c D₀ c m ≤ ArithmeticFunction.vonMangoldt m` (`split off d = 1 ≤ Λ(m), and all d ≥ 2 terms are ≤ 0`!).
4. **`T183.4` (`twisted_fejerTent_one_mod_four_sum_eq`)**:
   Exact multiscale identity for `0 ≤ p`, `0 < h`, `1 ≤ D₀`, and `c : ℕ → ℝ`:
   `∑ d ∈ (Finset.Icc 1 D₀).filter Odd, c d * (d : ℝ) * (∑ k ∈ (Finset.Ioc ⌊p / (d : ℝ)⌋₊ ⌊(p + 2 * h) / (d : ℝ)⌋₊).filter (fun k ↦ (d * k) % 4 = 1), ArithmeticFunction.vonMangoldt k * fejerTentWeight (p / (d : ℝ)) (h / (d : ℝ)) k) = ∑ m ∈ (Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊).filter (fun m ↦ m % 4 = 1), (∑ d ∈ m.divisors.filter (fun d ↦ d ≤ D₀ ∧ Odd d), c d * ArithmeticFunction.vonMangoldt (m / d)) * fejerTentWeight p h m`!
   *Proof hint*: Use `T183.1` (`note fejerTentWeight p h (d * k) = 0` whenever `d * k ≤ ⌊p⌋₊` or `d * k > ⌊p + 2 * h⌋₊`, AND
   check `⌊p / d⌋₊ < k ↔ ⌊p⌋₊ < d * k`? CAREFUL: for `p : ℝ` (`0 ≤ p`) and `1 ≤ d`:
   `d * k ≤ ⌊p⌋₊ ↔ (d * k : ℝ) ≤ p ↔ (k : ℝ) ≤ p / (d : ℝ) ↔ k ≤ ⌊p / (d : ℝ)⌋₊` (`Nat.le_floor_iff` + `le_div_iff₀`)!
   WAIT — VERIFY BOTH ENDPOINTS RIGHT NOW:
   - `⌊p / (d : ℝ)⌋₊ < k ↔ ¬(k ≤ ⌊p / (d : ℝ)⌋₊) ↔ ¬((k : ℝ) ≤ p / (d : ℝ)) ↔ ¬(((d * k : ℕ) : ℝ) ≤ p) ↔ ¬(d * k ≤ ⌊p⌋₊) ↔ ⌊p⌋₊ < d * k`!!
   - `k ≤ ⌊(p + 2 * h) / (d : ℝ)⌋₊ ↔ (k : ℝ) ≤ (p + 2 * h) / (d : ℝ) ↔ ((d * k : ℕ) : ℝ) ≤ p + 2 * h ↔ d * k ≤ ⌊p + 2 * h⌋₊` (`note (p + 2 * h : ℝ) / d`: write `(p + 2 * h) / d = p / d + 2 * (h / d)`!)!!
   **IT IS AN EXACT BIJECTION ON `(d, k) ↔ (m = d * k, d ∈ m.divisors)` EVEN FOR REAL `p, h` (`ZERO BOUNDARY DISCREPANCY`)!!**).

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T183.1 (Exact Physical-Space `(a / d, h / d)` Scaling of `fejerTentWeight`)**:
For `0 ≤ a`, `0 ≤ h`, `1 ≤ d`, and `k : ℕ`, `(d : ℝ) * fejerTentWeight (a / d) (h / d) k = fejerTentWeight a h (d * k)`. -/
theorem mul_fejerTentWeight_div_eq {a h : ℝ} {d : ℕ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hd : 1 ≤ d) (k : ℕ) :
    (d : ℝ) * fejerTentWeight (a / (d : ℝ)) (h / (d : ℝ)) k =
      fejerTentWeight a h (d * k) := by
  have _ := ha
  have _ := hh
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := hd_pos.le
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  unfold fejerTentWeight
  rw [mul_max_of_nonneg _ _ hd_nonneg, mul_zero]
  congr 1
  have habs :
      (d : ℝ) * |(k : ℝ) - (a / (d : ℝ) + h / (d : ℝ))| = |((d * k : ℕ) : ℝ) - (a + h)| := by
    calc (d : ℝ) * |(k : ℝ) - (a / (d : ℝ) + h / (d : ℝ))|
        = |(d : ℝ)| * |(k : ℝ) - (a / (d : ℝ) + h / (d : ℝ))| := by rw [abs_of_nonneg hd_nonneg]
      _ = |(d : ℝ) * ((k : ℝ) - (a / (d : ℝ) + h / (d : ℝ)))| := (abs_mul _ _).symm
      _ = |((d * k : ℕ) : ℝ) - (a + h)| := by
          congr 1
          push_cast
          field_simp
  rw [mul_sub, mul_div_cancel₀ _ hd_ne, habs]

/-- **T183.2 (Exact Spectral-Space `(a / d, h / d)` Dirichlet-Twist Scaling of `fejerTentKernel`)**:
For `0 < a`, `0 < h`, `1 ≤ d`, and `s : ℂ`, `(d : ℂ) * fejerTentKernel (a / d) (h / d) s = (d : ℂ)^(-s) * fejerTentKernel a h s`. -/
theorem mul_fejerTentKernel_div_eq_cpow_neg_mul {a h : ℝ} {d : ℕ}
    (ha : 0 < a) (hh : 0 < h) (hd : 1 ≤ d) (s : ℂ) :
    (d : ℂ) * fejerTentKernel (a / (d : ℝ)) (h / (d : ℝ)) s =
      ((d : ℂ) ^ (-s)) * fejerTentKernel a h s := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : ∀ x : ℝ, 0 < x →
      ((x / (d : ℝ) : ℝ) : ℂ) ^ (s + 1) = (d : ℂ) ^ (-(s + 1)) * (x : ℂ) ^ (s + 1) := by
    intro x hx
    have hmul : (d : ℂ) ^ (s + 1) * ((x / (d : ℝ) : ℝ) : ℂ) ^ (s + 1) = (x : ℂ) ^ (s + 1) := by
      have hc : (d : ℂ) = ((d : ℝ) : ℂ) := rfl
      rw [hc, ← Complex.mul_cpow_ofReal_nonneg hd_pos.le (div_nonneg hx.le hd_pos.le),
        ← Complex.ofReal_mul, mul_div_cancel₀ _ hd_pos.ne']
    calc ((x / (d : ℝ) : ℝ) : ℂ) ^ (s + 1)
        = (d : ℂ) ^ (-(s + 1)) * ((d : ℂ) ^ (s + 1) * ((x / (d : ℝ) : ℝ) : ℂ) ^ (s + 1)) := by
          rw [← mul_assoc, ← Complex.cpow_add _ _ hd_ne, neg_add_cancel, Complex.cpow_zero, one_mul]
      _ = (d : ℂ) ^ (-(s + 1)) * (x : ℂ) ^ (s + 1) := by rw [hmul]
  have hd_rel : (d : ℂ) * (d : ℂ) ^ (-(s + 1)) = (d : ℂ) ^ (-s) := by
    conv_lhs => lhs; rw [← Complex.cpow_one (d : ℂ)]
    rw [← Complex.cpow_add _ _ hd_ne]
    ring_nf
  have h1 := hpow (a + 2 * h) (by linarith)
  have h2 := hpow (a + h) (by linarith)
  have h3 := hpow a ha
  have h_div_add : a / (d : ℝ) + 2 * (h / (d : ℝ)) = (a + 2 * h) / (d : ℝ) := by ring
  have h_div_add1 : a / (d : ℝ) + h / (d : ℝ) = (a + h) / (d : ℝ) := by ring
  unfold fejerTentKernel
  rw [h_div_add, h_div_add1, h1, h2, h3]
  calc (d : ℂ) *
        (((d : ℂ) ^ (-(s + 1)) * ((a + 2 * h : ℝ) : ℂ) ^ (s + 1) -
            2 * ((d : ℂ) ^ (-(s + 1)) * ((a + h : ℝ) : ℂ) ^ (s + 1)) +
            (d : ℂ) ^ (-(s + 1)) * (a : ℂ) ^ (s + 1)) /
          (s * (s + 1)))
      = ((d : ℂ) * (d : ℂ) ^ (-(s + 1))) *
          ((((a + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((a + h : ℝ) : ℂ) ^ (s + 1) +
              (a : ℂ) ^ (s + 1)) /
            (s * (s + 1))) := by ring
    _ = (d : ℂ) ^ (-s) *
          ((((a + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((a + h : ℝ) : ℂ) ^ (s + 1) +
              (a : ℂ) ^ (s + 1)) /
            (s * (s + 1))) := by rw [hd_rel]

private lemma twisted_vonMangoldt_conv_prime_of_one_le {D₀ : ℕ} (hD₀ : 1 ≤ D₀) {c : ℕ → ℝ}
    (hc1 : c 1 = 1) :
    ∀ m : ℕ, m.Prime → Odd m → D₀ < m →
      (∑ d ∈ m.divisors.filter (fun d ↦ d ≤ D₀ ∧ Odd d),
        c d * ArithmeticFunction.vonMangoldt (m / d)) = Real.log (m : ℝ) := by
  intro m hm _ hDm
  have hfilt : m.divisors.filter (fun d ↦ d ≤ D₀ ∧ Odd d) = {1} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd_dvd, _⟩, hd_le, _⟩
      rcases hm.eq_one_or_self_of_dvd d hd_dvd with rfl | rfl
      · rfl
      · omega
    · rintro rfl
      exact ⟨⟨one_dvd m, hm.ne_zero⟩, hD₀, by decide⟩
  rw [hfilt, Finset.sum_singleton, hc1, Nat.div_one, one_mul,
    ArithmeticFunction.vonMangoldt_apply_prime hm]

/-- **T183.3 (Composite-Nonpositive & Prime-Preserving Finite Odd Dirichlet Convolution)**:
Whenever `1 ≤ D₀`, `c 1 = 1`, and `∀ d ≥ 2, c d ≤ 0`, `∑_{d ∣ m, d ≤ D₀, Odd d} c d * Λ(m / d)` equals `log m` on odd primes `m > D₀`,
is `≤ 0` on **every** non-prime-power `m`, and never exceeds `Λ(m)`. -/
theorem twisted_vonMangoldt_conv_prime_and_composite {D₀ : ℕ} {c : ℕ → ℝ}
    (hD₀ : 1 ≤ D₀) (hc1 : c 1 = 1) (hc_neg : ∀ d : ℕ, 2 ≤ d → c d ≤ 0) :
    (∀ m : ℕ, m.Prime → Odd m → D₀ < m →
      (∑ d ∈ m.divisors.filter (fun d ↦ d ≤ D₀ ∧ Odd d),
        c d * ArithmeticFunction.vonMangoldt (m / d)) = Real.log (m : ℝ)) ∧
    (∀ m : ℕ, ¬ IsPrimePow m →
      (∑ d ∈ m.divisors.filter (fun d ↦ d ≤ D₀ ∧ Odd d),
        c d * ArithmeticFunction.vonMangoldt (m / d)) ≤ 0) ∧
    (∀ m : ℕ,
      (∑ d ∈ m.divisors.filter (fun d ↦ d ≤ D₀ ∧ Odd d),
        c d * ArithmeticFunction.vonMangoldt (m / d)) ≤ ArithmeticFunction.vonMangoldt m) := by
  refine ⟨twisted_vonMangoldt_conv_prime_of_one_le hD₀ hc1, ?_, ?_⟩
  · intro m hm
    refine Finset.sum_nonpos fun d hd ↦ ?_
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rcases eq_or_ne d 1 with rfl | hd1
    · rw [Nat.div_one, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hm, mul_zero]
    · have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hd.1.2)
      have hd2 : 2 ≤ d := by omega
      exact mul_nonpos_of_nonpos_of_nonneg (hc_neg d hd2) ArithmeticFunction.vonMangoldt_nonneg
  · intro m
    let S := m.divisors.filter (fun d ↦ d ≤ D₀ ∧ Odd d)
    have htail : ∀ d ∈ S, d ≠ 1 → c d * ArithmeticFunction.vonMangoldt (m / d) ≤ 0 := by
      intro d hd hd1
      have hd' : d ∈ m.divisors := (Finset.mem_filter.mp hd).1
      rw [Nat.mem_divisors] at hd'
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd'.1 (Nat.pos_of_ne_zero hd'.2)
      have hd2 : 2 ≤ d := by omega
      exact mul_nonpos_of_nonpos_of_nonneg (hc_neg d hd2) ArithmeticFunction.vonMangoldt_nonneg
    by_cases h1 : 1 ∈ S
    · rw [← Finset.add_sum_erase S _ h1]
      have h_rest :
          ∑ d ∈ S.erase 1, c d * ArithmeticFunction.vonMangoldt (m / d) ≤ 0 :=
        Finset.sum_nonpos fun d hd ↦
          htail d (Finset.mem_of_mem_erase hd) (Finset.ne_of_mem_erase hd)
      rw [hc1, Nat.div_one, one_mul]
      linarith
    · have h_all : ∑ d ∈ S, c d * ArithmeticFunction.vonMangoldt (m / d) ≤ 0 :=
        Finset.sum_nonpos fun d hd ↦ htail d hd (fun hd1 ↦ h1 (hd1 ▸ hd))
      exact h_all.trans ArithmeticFunction.vonMangoldt_nonneg

private lemma floor_div_lt_iff_floor_lt_mul_t183 {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ⌊x / (d : ℝ)⌋₊ < k ↔ ⌊x⌋₊ < d * k := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [Nat.floor_lt (div_nonneg hx hd_pos.le), Nat.floor_lt hx, div_lt_iff₀ hd_pos]
  push_cast
  rw [mul_comm]

private lemma le_floor_div_iff_mul_le_floor_t183 {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    k ≤ ⌊x / (d : ℝ)⌋₊ ↔ d * k ≤ ⌊x⌋₊ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [Nat.le_floor_iff (div_nonneg hx hd_pos.le), Nat.le_floor_iff hx, le_div_iff₀ hd_pos]
  push_cast
  rw [mul_comm]

/-- **T183.4 (Exact Multiscale `1 (mod 4)` Twisted Fejér-Tent Summation Identity)**:
Identifies the `c_d * d`-weighted sum of `(p / d, h / d)` `1 (mod 4)` Fejér tents with the twisted-convolution
`1 (mod 4)` Fejér tent on `(⌊p⌋₊, ⌊p + 2 * h⌋₊]` with zero boundary error. -/
theorem twisted_fejerTent_one_mod_four_sum_eq {p h : ℝ} {D₀ : ℕ} (hp : 0 ≤ p) (hh : 0 < h)
    (c : ℕ → ℝ) :
    (∑ d ∈ (Finset.Icc 1 D₀).filter Odd,
      c d * (d : ℝ) *
        (∑ k ∈ (Finset.Ioc ⌊p / (d : ℝ)⌋₊ ⌊p / (d : ℝ) + 2 * (h / (d : ℝ))⌋₊).filter
            (fun k ↦ (d * k) % 4 = 1),
          ArithmeticFunction.vonMangoldt k * fejerTentWeight (p / (d : ℝ)) (h / (d : ℝ)) k)) =
    ∑ m ∈ (Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊).filter (fun m ↦ m % 4 = 1),
      (∑ d ∈ m.divisors.filter (fun d ↦ d ≤ D₀ ∧ Odd d),
        c d * ArithmeticFunction.vonMangoldt (m / d)) * fejerTentWeight p h m := by
  let D_set : Finset ℕ := (Finset.Icc 1 D₀).filter Odd
  let K_set : ℕ → Finset ℕ := fun d ↦
    (Finset.Ioc ⌊p / (d : ℝ)⌋₊ ⌊p / (d : ℝ) + 2 * (h / (d : ℝ))⌋₊).filter
      (fun k ↦ (d * k) % 4 = 1)
  let M_set : Finset ℕ := (Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊).filter (fun m ↦ m % 4 = 1)
  let D_div : ℕ → Finset ℕ := fun m ↦ m.divisors.filter (fun d ↦ d ≤ D₀ ∧ Odd d)
  have hLHS :
      (∑ d ∈ D_set,
        c d * (d : ℝ) *
          (∑ k ∈ K_set d,
            ArithmeticFunction.vonMangoldt k * fejerTentWeight (p / (d : ℝ)) (h / (d : ℝ)) k)) =
      ∑ x ∈ D_set.sigma K_set,
        c x.1 * ArithmeticFunction.vonMangoldt x.2 * fejerTentWeight p h (x.1 * x.2) := by
    have h1 :
        (∑ d ∈ D_set,
          c d * (d : ℝ) *
            (∑ k ∈ K_set d,
              ArithmeticFunction.vonMangoldt k * fejerTentWeight (p / (d : ℝ)) (h / (d : ℝ)) k)) =
        ∑ d ∈ D_set, ∑ k ∈ K_set d,
          c d * ArithmeticFunction.vonMangoldt k * fejerTentWeight p h (d * k) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc c d * (d : ℝ) *
            (ArithmeticFunction.vonMangoldt k * fejerTentWeight (p / (d : ℝ)) (h / (d : ℝ)) k)
          = c d * ArithmeticFunction.vonMangoldt k *
              ((d : ℝ) * fejerTentWeight (p / (d : ℝ)) (h / (d : ℝ)) k) := by ring
        _ = c d * ArithmeticFunction.vonMangoldt k * fejerTentWeight p h (d * k) := by
            rw [mul_fejerTentWeight_div_eq hp hh.le hd1 k]
    rw [h1]
    exact Finset.sum_sigma' D_set K_set
      (fun d k ↦ c d * ArithmeticFunction.vonMangoldt k * fejerTentWeight p h (d * k))
  have hRHS :
      (∑ m ∈ M_set,
        (∑ d ∈ D_div m, c d * ArithmeticFunction.vonMangoldt (m / d)) * fejerTentWeight p h m) =
      ∑ y ∈ M_set.sigma D_div,
        c y.2 * ArithmeticFunction.vonMangoldt (y.1 / y.2) * fejerTentWeight p h y.1 := by
    have h1 :
        (∑ m ∈ M_set,
          (∑ d ∈ D_div m, c d * ArithmeticFunction.vonMangoldt (m / d)) * fejerTentWeight p h m) =
        ∑ m ∈ M_set, ∑ d ∈ D_div m,
          c d * ArithmeticFunction.vonMangoldt (m / d) * fejerTentWeight p h m := by
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_mul ..
    rw [h1]
    exact Finset.sum_sigma' M_set D_div
      (fun m d ↦ c d * ArithmeticFunction.vonMangoldt (m / d) * fejerTentWeight p h m)
  rw [hLHS, hRHS]
  refine Finset.sum_nbij' (fun x ↦ ⟨x.1 * x.2, x.1⟩) (fun y ↦ ⟨y.2, y.1 / y.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, k⟩ hx
    simp only [Finset.mem_sigma, D_set, K_set, M_set, D_div, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_Ioc, Nat.mem_divisors] at hx ⊢
    rcases hx with ⟨⟨⟨hd1, hdD₀⟩, hd_odd⟩, ⟨⟨hk1, hk2⟩, hmod⟩⟩
    have hdiv_add : p / (d : ℝ) + 2 * (h / (d : ℝ)) = (p + 2 * h) / (d : ℝ) := by ring
    rw [hdiv_add] at hk2
    have hlt : ⌊p⌋₊ < d * k := (floor_div_lt_iff_floor_lt_mul_t183 hp hd1 k).mp hk1
    have hle : d * k ≤ ⌊p + 2 * h⌋₊ :=
      (le_floor_div_iff_mul_le_floor_t183 (by linarith) hd1 k).mp hk2
    refine ⟨⟨⟨hlt, hle⟩, hmod⟩, ⟨⟨dvd_mul_right d k, by omega⟩, hdD₀, hd_odd⟩⟩
  · rintro ⟨m, d⟩ hy
    simp only [Finset.mem_sigma, D_set, K_set, M_set, D_div, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_Ioc, Nat.mem_divisors] at hy ⊢
    rcases hy with ⟨⟨⟨hm1, hm2⟩, hmod⟩, ⟨⟨hd_dvd, hm0⟩, hdD₀, hd_odd⟩⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hm0)
    have hd1 : 1 ≤ d := hd_pos
    have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
    have hdiv_add : p / (d : ℝ) + 2 * (h / (d : ℝ)) = (p + 2 * h) / (d : ℝ) := by ring
    refine ⟨⟨⟨hd1, hdD₀⟩, hd_odd⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · exact (floor_div_lt_iff_floor_lt_mul_t183 hp hd1 (m / d)).mpr (by rw [hmul]; exact hm1)
    · rw [hdiv_add]
      exact (le_floor_div_iff_mul_le_floor_t183 (by linarith) hd1 (m / d)).mpr
        (by rw [hmul]; exact hm2)
    · rw [hmul]; exact hmod
  · rintro ⟨d, k⟩ hx
    simp only [Finset.mem_sigma, D_set, Finset.mem_filter, Finset.mem_Icc] at hx
    have hd_pos : 0 < d := hx.1.1.1
    simp [Nat.mul_div_right k hd_pos]
  · rintro ⟨m, d⟩ hy
    simp only [Finset.mem_sigma, D_div, Finset.mem_filter, Nat.mem_divisors] at hy
    simp [Nat.mul_div_cancel' hy.2.1.1]
  · rintro ⟨d, k⟩ hx
    simp only [Finset.mem_sigma, D_set, Finset.mem_filter, Finset.mem_Icc] at hx
    have hd_pos : 0 < d := hx.1.1.1
    simp [Nat.mul_div_right k hd_pos]

end Andrica
